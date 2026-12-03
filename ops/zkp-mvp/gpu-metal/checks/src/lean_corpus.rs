//! Optional data-dependent elaboration checks. The original sources always
//! participate in the lexical scan. If the authorized inputs are absent,
//! independently compile the same declarations without the recorded `#eval`
//! and use that fresh object for the declaration inventory.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use super::lean_source::LeanFile;

struct Input {
    override_env: &'static str,
    default_path: &'static str,
}

struct Corpus {
    module: &'static str,
    inputs: &'static [Input],
    /// Exact final command that performs the external read. A changed block
    /// must be reviewed, rather than accidentally stripping declarations.
    eval: &'static str,
}

const CORPORA: &[Corpus] = &[Corpus {
    module: "ZK60Formal.CoverW16MCheck",
    inputs: &[
        Input { override_env: "L23_L9_CORPUS", default_path: "results/zk60_lean_l9_20261107/corpus.txt" },
        Input { override_env: "L23_L9_FRAME", default_path: "results/zk60_lean_l9_20261107/fork_frame.bin" },
        Input { override_env: "L23_L10_CORPUS", default_path: "corpus_w16r2.txt" },
    ],
    eval: r#"#eval show IO Unit from do
  let c := (← IO.getEnv "L23_L9_CORPUS").getD "results/zk60_lean_l9_20261107/corpus.txt"
  let f := (← IO.getEnv "L23_L9_FRAME").getD "results/zk60_lean_l9_20261107/fork_frame.bin"
  let l := (← IO.getEnv "L23_L10_CORPUS").getD "corpus_w16r2.txt"
  let r ← ZK60.Exec.Block.MCheck.run c f l
  if r ≠ 0 then throw (IO.userError "MFunCheck failed")"#,
}];

pub struct CorpusBuild {
    pub root: PathBuf,
    pub source: PathBuf,
    pub object: PathBuf,
    pub declarations_only: bool,
}

fn without_eval<'a>(source: &'a str, eval: &str) -> Result<&'a str, &'static str> {
    source.trim_end_matches(['\r', '\n']).strip_suffix(eval).filter(|prefix| prefix.ends_with('\n'))
        .ok_or("the recorded corpus #eval is not an exact final command; review its manifest entry")
}

fn missing_inputs(repo: &Path, inputs: &[Input]) -> Vec<PathBuf> {
    inputs.iter().filter_map(|input| {
        let relative_or_absolute = std::env::var_os(input.override_env)
            .map_or_else(|| PathBuf::from(input.default_path), PathBuf::from);
        let resolved = repo.join(relative_or_absolute);
        (!resolved.is_file()).then_some(resolved)
    }).collect()
}

pub fn stage(
    repo: &Path,
    work: &Path,
    files: &BTreeMap<String, LeanFile>,
) -> Result<BTreeMap<String, CorpusBuild>, String> {
    stage_entries(repo, work, files, CORPORA)
}

fn stage_entries(
    repo: &Path,
    work: &Path,
    files: &BTreeMap<String, LeanFile>,
    corpora: &[Corpus],
) -> Result<BTreeMap<String, CorpusBuild>, String> {
    for (module, file) in files {
        if file.eval_with_file_io && !corpora.iter().any(|c| c.module == module.as_str()) {
            return Err(format!("{}: #eval and IO.FS in an unlisted Lean module; register the corpus inputs or keep the check out of elaboration", file.path.display()));
        }
    }
    let mut staged = BTreeMap::new();
    for entry in corpora {
        let original = &files.get(entry.module).ok_or_else(|| format!("missing listed Lean corpus module {}", entry.module))?.path;
        let text = fs::read_to_string(original).map_err(|e| format!("read {}: {e}", original.display()))?;
        let declarations = without_eval(&text, entry.eval).map_err(|e| format!("{}: {e}", original.display()))?;
        let missing = missing_inputs(repo, entry.inputs);
        let declarations_only = !missing.is_empty();
        for path in missing {
            println!("zk lean corpus {}: SKIPPED (data missing: {})", entry.module, path.display());
        }
        let relative = entry.module.replace('.', "/");
        let stage = work.join("corpus-objects");
        let object = stage.join(&relative).with_extension("olean");
        fs::create_dir_all(object.parent().expect("module path is beneath root"))
            .map_err(|e| format!("create directory for {}: {e}", object.display()))?;
        let (root, source) = if declarations_only {
            let source = stage.join(&relative).with_extension("lean");
            fs::write(&source, declarations).map_err(|e| format!("write {}: {e}", source.display()))?;
            (stage, source)
        } else {
            // Compile the original every time. Lake's cache tracks source,
            // not changes to the inputs read by this elaboration-time test.
            (repo.join("formal"), original.clone())
        };
        staged.insert(entry.module.to_owned(), CorpusBuild { root, source, object, declarations_only });
    }
    Ok(staged)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn absent_data_keeps_declarations_and_present_data_uses_the_original() {
        let tmp = std::env::temp_dir().join(format!("zk-lean-corpus-fixture-{}", std::process::id()));
        let src_dir = tmp.join("formal/ZK60Formal");
        let work = tmp.join("logs");
        let original = src_dir.join("CorpusFixture.lean");
        let module = "ZK60Formal.CorpusFixture";
        let check = "#eval IO.FS.readFile \"fixture.dat\"";
        let declarations = "def kept := 2\n\n";
        let entry = Corpus {
            module,
            inputs: &[Input { override_env: "ZK_LEAN_CORPUS_UNIT_TEST_OVERRIDE", default_path: "fixture.dat" }],
            eval: check,
        };
        fs::create_dir_all(&src_dir).unwrap();
        fs::write(&original, format!("{declarations}{check}\n")).unwrap();
        let files = BTreeMap::from([(module.to_owned(), LeanFile {
            path: original.clone(), imports: vec![], declares_main: false, eval_with_file_io: true,
        })]);
        let unlisted = stage_entries(&tmp, &work, &files, &[]).err().unwrap();
        assert!(unlisted.contains("unlisted Lean module"));
        let entries = [entry];
        let missing = stage_entries(&tmp, &work, &files, &entries).unwrap();
        assert!(missing[module].declarations_only);
        assert_eq!(fs::read_to_string(&missing[module].source).unwrap(), declarations);
        assert!(missing[module].object.ends_with("ZK60Formal/CorpusFixture.olean"));
        fs::write(tmp.join("fixture.dat"), "sample").unwrap();
        let present = stage_entries(&tmp, &work, &files, &entries).unwrap();
        assert!(!present[module].declarations_only);
        assert_eq!(present[module].source, original);
        fs::remove_dir_all(tmp).unwrap();
    }

    #[test]
    fn removes_only_the_exact_final_eval_command() {
        let command = "#eval IO.println \"check\"";
        assert_eq!(without_eval("def kept := 2\n\n#eval IO.println \"check\"\n", command), Ok("def kept := 2\n\n"));
        assert!(without_eval("def kept := 2\n#eval IO.println \"different check\"\n", command).is_err());
        assert!(without_eval("def kept := 2\n#eval IO.println \"check\"\ndef keptToo := 3\n", command).is_err());
        assert!(without_eval("def kept := 2 -- #eval IO.println \"check\"\n", command).is_err());
    }
}
