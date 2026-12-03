//! Lean source inventory before compilation. Declaration names themselves
//! come from exported Lean metadata, not a source approximation of scopes.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug)]
pub struct LeanFile {
    pub path: PathBuf,
    pub imports: Vec<String>,
    pub declares_main: bool,
    pub eval_with_file_io: bool,
}

#[derive(Clone, Copy, Debug)]
struct Token<'a> {
    text: &'a str,
    line: usize,
    identifier: bool,
}

fn identifier_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

fn identifier_continue(c: char) -> bool {
    identifier_start(c) || c.is_alphanumeric() || matches!(c, '\'' | '\u{2032}' | '\u{2033}')
        || ('\u{2080}'..='\u{209f}').contains(&c)
        || ('\u{0300}'..='\u{036f}').contains(&c)
}

/// Lex just enough Lean to distinguish code tokens from nested comments,
/// conventional/raw strings, char literals and quotes around identifiers.
/// No keyword match is made inside those lexical regions.
fn lex(src: &str) -> Result<Vec<Token<'_>>, String> {
    lex_region(src, 0, 1, false).map(|(_, _, tokens)| tokens)
}

fn lex_region(src: &str, mut i: usize, mut line: usize, in_interpolation: bool)
    -> Result<(usize, usize, Vec<Token<'_>>), String>
{
    let bytes = src.as_bytes();
    let mut tokens = Vec::new();
    let mut braces = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"--") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i..].starts_with(b"/-") {
            let start_line = line;
            let mut depth = 1usize;
            i += 2;
            while i < bytes.len() && depth != 0 {
                if bytes[i..].starts_with(b"/-") {
                    depth += 1;
                    i += 2;
                } else if bytes[i..].starts_with(b"-/") {
                    depth -= 1;
                    i += 2;
                } else {
                    line += (bytes[i] == b'\n') as usize;
                    i += 1;
                }
            }
            if depth != 0 {
                return Err(format!("{start_line}: unterminated Lean block comment"));
            }
            continue;
        }

        // Raw strings use r"..." or r###"..."###; match the exact fence.
        if bytes[i] == b'r' {
            let mut quote = i + 1;
            while bytes.get(quote) == Some(&b'#') {
                quote += 1;
            }
            if bytes.get(quote) == Some(&b'"') {
                let start_line = line;
                let hashes = quote - i - 1;
                i = quote + 1;
                let mut closed = false;
                while i < bytes.len() {
                    if bytes[i] == b'"' && bytes.get(i + 1..i + 1 + hashes)
                        .is_some_and(|tail| tail.iter().all(|b| *b == b'#'))
                    {
                        i += 1 + hashes;
                        closed = true;
                        break;
                    }
                    line += (bytes[i] == b'\n') as usize;
                    i += 1;
                }
                if !closed {
                    return Err(format!("{start_line}: unterminated Lean raw string"));
                }
                continue;
            }
        }

        let c = src[i..].chars().next().expect("character boundary");
        if c == '"' {
            let start_line = line;
            let interpolated = i >= 2 && matches!(&bytes[i - 2..i], b"s!" | b"m!" | b"f!");
            let mut escaped = false;
            let mut closed = false;
            i += 1;
            while i < bytes.len() {
                let b = bytes[i];
                i += 1;
                line += (b == b'\n') as usize;
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    closed = true;
                    break;
                } else if b == b'{' && interpolated {
                    // An interpolated argument is Lean code, not part of
                    // the string text. It can itself contain strings.
                    let (end, end_line, inner) = lex_region(src, i, line, true)?;
                    tokens.extend(inner);
                    i = end;
                    line = end_line;
                }
            }
            if !closed {
                return Err(format!("{start_line}: unterminated Lean string"));
            }
            continue;
        }
        if c == '\'' {
            // An identifier's apostrophe is consumed below. Here a valid
            // character literal has a closing quote on this source line.
            let rest = &src[i + 1..];
            if let Some(ch) = rest.chars().next() {
                if ch == '\\' {
                    let mut escaped = false;
                    let mut end = i + 1;
                    while end < bytes.len() && bytes[end] != b'\n' {
                        let b = bytes[end];
                        end += 1;
                        if escaped { escaped = false; }
                        else if b == b'\\' { escaped = true; }
                        else if b == b'\'' { i = end; break; }
                    }
                    if i == end { continue; }
                } else if ch != '\n' && bytes.get(i + 1 + ch.len_utf8()) == Some(&b'\'') {
                    i += 2 + ch.len_utf8();
                    continue;
                }
            }
        }
        if c == '«' {
            let start = i;
            let start_line = line;
            i += c.len_utf8();
            let Some(end) = src[i..].find('»') else {
                return Err(format!("{start_line}: unterminated Lean quoted identifier"));
            };
            i += end + '»'.len_utf8();
            line += bytes[start..i].iter().filter(|&&b| b == b'\n').count();
            tokens.push(Token { text: &src[start..i], line: start_line, identifier: true });
            continue;
        }
        if c.is_whitespace() {
            i += c.len_utf8();
            continue;
        }
        if in_interpolation {
            match c {
                '{' => braces += 1,
                '}' if braces == 0 => return Ok((i + 1, line, tokens)),
                '}' => braces -= 1,
                _ => {}
            }
        }
        let start = i;
        i += c.len_utf8();
        let identifier = identifier_start(c);
        if identifier {
            while let Some(next) = src[i..].chars().next() {
                if !identifier_continue(next) {
                    break;
                }
                i += next.len_utf8();
            }
        }
        tokens.push(Token { text: &src[start..i], line, identifier });
    }
    if in_interpolation {
        Err(format!("{line}: unterminated Lean string interpolation"))
    } else {
        Ok((i, line, tokens))
    }
}

fn hole_lines<'a>(tokens: &'a [Token<'a>]) -> impl Iterator<Item = (usize, &'a str)> + 'a {
    tokens.iter().enumerate().filter_map(|(i, tok)| {
        // Backtick names are syntax data (`sorryAx` can be the subject of a
        // checker). The existing compiled axiom check remains authoritative.
        let quoted_name = i > 0 && tokens[i - 1].text == "`";
        (tok.identifier && !quoted_name && matches!(tok.text, "sorry" | "admit" | "sorryAx" | "«sorryAx»"))
            .then_some((tok.line, tok.text))
    })
}

fn imports(tokens: &[Token<'_>]) -> Vec<String> {
    let mut result = BTreeSet::new();
    for (i, tok) in tokens.iter().enumerate() {
        if tok.text != "import" || !tok.identifier {
            continue;
        }
        let mut pos = i + 1;
        // Lean's header grammar accepts one module per directive:
        // `public` / `meta` precede `import`, while `all` follows it.
        if tokens.get(pos).is_some_and(|t| t.text == "all") {
            pos += 1;
        }
        let Some(first) = tokens.get(pos).filter(|t| t.text == "ZK60Formal") else { continue };
        let mut name = first.text.to_owned();
        pos += 1;
        while let (Some(dot), Some(part)) = (tokens.get(pos), tokens.get(pos + 1)) {
            if dot.text != "." || !part.identifier || part.line != first.line {
                break;
            }
            name.push('.');
            name.push_str(part.text);
            pos += 2;
        }
        result.insert(name);
    }
    result.into_iter().collect()
}

fn read_file(path: PathBuf, holes: &mut Vec<String>) -> Result<LeanFile, String> {
    let src = fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let tokens = lex(&src).map_err(|e| format!("{}:{e}", path.display()))?;
    for (line, marker) in hole_lines(&tokens) {
        holes.push(format!("{}:{line}: prohibited Lean placeholder `{marker}`", path.display()));
    }
    let declares_main = tokens.windows(2).any(|ts| ts[0].text == "def" && ts[1].text == "main");
    let imports = imports(&tokens);
    // A source-level tripwire for unregistered corpus checks. Indirect
    // dependency I/O is still executed by the mandatory ordinary build.
    let has_eval = tokens.windows(2).any(|ts| ts[0].text == "#" && ts[1].text == "eval");
    let has_file_io = tokens.windows(3).any(|ts| ts[0].text == "IO" && ts[1].text == "." && ts[2].text == "FS");
    Ok(LeanFile { path, imports, declares_main, eval_with_file_io: has_eval && has_file_io })
}

fn walk(dir: &Path, root: &Path, files: &mut BTreeMap<String, LeanFile>, holes: &mut Vec<String>) -> Result<(), String> {
    for entry in fs::read_dir(dir).map_err(|e| format!("read {}: {e}", dir.display()))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let path = entry.path();
        let kind = entry.file_type().map_err(|e| format!("stat {}: {e}", path.display()))?;
        if kind.is_dir() {
            walk(&path, root, files, holes)?;
        } else if kind.is_file() && path.extension().is_some_and(|s| s == "lean") {
            let relative = path.strip_prefix(root).expect("path beneath source root").with_extension("");
            let mut name = String::from("ZK60Formal");
            for part in &relative {
                let part = part.to_str().ok_or_else(|| format!("non-UTF-8 Lean path {}", path.display()))?;
                let mut chars = part.chars();
                if !chars.next().is_some_and(identifier_start) || !chars.all(identifier_continue) {
                    return Err(format!("unsupported Lean module path {}", path.display()));
                }
                name.push('.');
                name.push_str(part);
            }
            files.insert(name, read_file(path, holes)?);
        }
    }
    Ok(())
}

pub fn check_and_discover(root: &Path) -> Result<BTreeMap<String, LeanFile>, String> {
    let mut files = BTreeMap::new();
    let mut holes = Vec::new();
    walk(root, root, &mut files, &mut holes)?;
    if files.is_empty() {
        return Err(format!("no Lean modules in {}", root.display()));
    }
    // Include the sibling root module as well as every module below it.
    files.insert("ZK60Formal".into(), read_file(root.with_extension("lean"), &mut holes)?);
    holes.sort();
    if !holes.is_empty() {
        return Err(format!("Lean source placeholder check failed:\n{}", holes.join("\n")));
    }
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn placeholder_tokens_exclude_comments_strings_and_names() {
        let source = "-- sorry\n/- /- admit -/ sorryAx -/\ndef s := \"sorry\\\" admit\"\n\
                      def r := r##\"sorry \"# admit\"##\ndef «sorry» := 1\n\
                      def ts := [\"ordinary\", \"admit\"]\ntheorem t : True := by sorry\n\
                      theorem u : True := by admit\ndef sorrySuffix := true\n";
        let ts = lex(source).unwrap();
        assert_eq!(hole_lines(&ts).collect::<Vec<_>>(), [(7, "sorry"), (8, "admit")]);
    }

    #[test]
    fn import_closure_understands_nested_modules_without_comments() {
        let ts = lex("-- import ZK60Formal.Fake\npublic meta import ZK60Formal.Lib.Core\n\
                      import all ZK60Formal.Lib.Shapes import ZK60Formal.Fold\nimport Lean\n").unwrap();
        assert_eq!(imports(&ts), ["ZK60Formal.Fold", "ZK60Formal.Lib.Core", "ZK60Formal.Lib.Shapes"]);
    }

    #[test]
    fn zero_fence_raw_string_and_separated_application_are_distinct() {
        let ts = lex(r##"def raw := r"sorry\" -- raw backslash does not escape the closing quote
                       def applied := r "ordinary \" sorry"
                       def x := @«sorryAx»
                       def «sorry» := 1
                       theorem t : True := by sorry"##).unwrap();
        assert_eq!(hole_lines(&ts).collect::<Vec<_>>(), [(3, "«sorryAx»"), (5, "sorry")]);
    }

    #[test]
    fn inventory_checks_both_the_root_and_nested_sources() {
        let tmp = std::env::temp_dir().join(format!("zk-lean-source-fixture-{}", std::process::id()));
        let root = tmp.join("ZK60Formal");
        let top = tmp.join("ZK60Formal.lean");
        let leaf = root.join("Lib").join("Foo.lean");
        fs::create_dir_all(leaf.parent().unwrap()).unwrap();
        fs::write(&top, "import ZK60Formal.Lib.Foo\nexample : True := by sorry\n").unwrap();
        fs::write(&leaf, "-- nothing to prove\nexample : True := by sorry\n").unwrap();
        let err = check_and_discover(&root).unwrap_err();
        assert!(err.contains("ZK60Formal.lean:2:"));
        assert!(err.contains("Lib/Foo.lean:2:"));
        fs::write(&top, "import ZK60Formal.Lib.Foo\n").unwrap();
        fs::write(&leaf, "example : True := by trivial\n").unwrap();
        let files = check_and_discover(&root).unwrap();
        assert_eq!(files["ZK60Formal"].imports, ["ZK60Formal.Lib.Foo"]);
        assert!(files.contains_key("ZK60Formal.Lib.Foo"));
        fs::remove_dir_all(tmp).unwrap();
    }

    #[test]
    fn unterminated_comment_does_not_hide_the_rest_of_a_source_file() {
        assert!(lex("/- missing - word sorry").unwrap_err().starts_with("1:"));
        assert!(lex("\"missing end").unwrap_err().starts_with("1:"));
    }

    #[test]
    fn string_interpolation_distinguishes_text_literals_from_lean_terms() {
        let src = "def x := s!\"sorry {String.length \"admit\"} literal\"\n\
                   def y := s!\"embedded proof {(by sorry : True)}\"\n";
        let ts = lex(src).unwrap();
        assert_eq!(hole_lines(&ts).collect::<Vec<_>>(), [(2, "sorry")]);
    }
}
