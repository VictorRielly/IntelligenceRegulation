//! Advisory evidence only. Neither a missing provider nor a failed report
//! changes the verdict of the already-completed type, witness and axiom checks.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use crate::lean_corpus::CorpusBuild;
use crate::lean_source::LeanFile;
use crate::run::{Expect, Guard, Run};

const BODY: &str = include_str!("../lean/hypotheses_body.lean");
const ROOTS: &str = include_str!("../lean/hypothesis_roots.tsv");
const ANCHORS: [&str; 2] = ["ZK60Formal.FSRbr", "ZK60Formal.FSChainRbr"];
const BATCH_SIZE: usize = 64;
const KNOWN_EMPTY: [(&str, &str); 2] = [
    ("FSEnc", "Finite Q and inhabited X, M, Ch: dec_enc injects unbounded List.replicate lengths into Q"),
    ("PItemChainEnc", "Finite Q and inhabited digest D: at a fixed d, ldec_link injects the unbounded PItem.sq counter into Q"),
];

#[derive(Default)]
struct Inventory {
    // Envelope-escaped values are opaque keys here. Do not attempt to parse
    // display names or pretty types from whitespace-delimited Lean messages.
    inputs: BTreeSet<[String; 7]>,
    producers: BTreeMap<String, BTreeSet<[String; 4]>>,
    unknown: BTreeSet<[String; 5]>,
    skipped: BTreeSet<[String; 3]>,
}

fn cols<const N: usize>(line: &str) -> Result<[String; N], String> {
    line.split('\t').map(str::to_owned).collect::<Vec<_>>().try_into()
        .map_err(|_: Vec<_>| format!("unexpected diagnostic record shape (expected {N} fields)"))
}

impl Inventory {
    fn collect(&mut self, text: &str, modules: &[String]) -> Result<(), String> {
        let expected: BTreeSet<_> = modules.iter().cloned().collect();
        let mut seen = BTreeSet::new();
        let mut local = Self::default();
        let mut done = None;
        for line in text.lines() {
            match line.split('\t').next().unwrap_or_default() {
                "HYP" => {
                    let [_, m, thm, i, binder, head, kind, ty] = cols(line)?;
                    if !expected.contains(&m) || i.parse::<usize>().is_err() {
                        return Err("wrong hypothesis owner or binder index".into());
                    }
                    local.inputs.insert([m, thm, i, binder, head, kind, ty]);
                }
                "PRODUCER" => {
                    let [_, m, decl, head, mode, ty] = cols(line)?;
                    if !expected.contains(&m) {
                        return Err("unexpected producer owner".into());
                    }
                    local.producers.entry(head).or_default().insert([m, decl, mode, ty]);
                }
                "HYP_UNKNOWN" => {
                    let [_, m, thm, i, binder, ty] = cols(line)?;
                    if !expected.contains(&m) || i.parse::<usize>().is_err() {
                        return Err("wrong unresolved input owner or binder index".into());
                    }
                    local.unknown.insert([m, thm, i, binder, ty]);
                }
                "HYP_DECL_UNKNOWN" => {
                    let [_, m, decl, limit] = cols(line)?;
                    if !expected.contains(&m) || !matches!(limit.as_str(), "heartbeat" | "recursion-depth")
                        || !local.skipped.insert([m, decl, limit])
                    {
                        return Err("invalid or duplicate unscanned declaration".into());
                    }
                }
                "HYP_MODULE" => {
                    let [_, m] = cols(line)?;
                    if !seen.insert(m) {
                        return Err("duplicated hypothesis-scan module".into());
                    }
                }
                "HYP_BATCH_DONE" => {
                    let [_, modules, rows, skipped] = cols(line)?;
                    if done.replace((modules, rows, skipped)).is_some() {
                        return Err("duplicated hypothesis-scan footer".into());
                    }
                }
                _ => {}
            }
        }
        if seen != expected || done != Some((modules.len().to_string(), local.inputs.len().to_string(), local.skipped.len().to_string())) {
            return Err("incomplete hypothesis-scan coverage or row count".into());
        }
        self.inputs.extend(local.inputs);
        self.unknown.extend(local.unknown);
        self.skipped.extend(local.skipped);
        for (head, rows) in local.producers {
            self.producers.entry(head).or_default().extend(rows);
        }
        Ok(())
    }

    fn named(&self, head: &str) -> impl Iterator<Item = &[String; 4]> {
        self.producers.get(head).into_iter().flatten().filter(|p| p[2] != "axiom")
    }
}

fn imports(modules: impl IntoIterator<Item = String>) -> String {
    modules.into_iter().chain(ANCHORS.into_iter().map(str::to_owned)).collect::<BTreeSet<_>>()
        .into_iter().map(|m| format!("import {m}\n")).collect()
}

fn input_batch(run: &mut Run, guard: Guard, formal: &str, modules: &[String], label: &str,
               staged: Option<(&str, &CorpusBuild)>, output: &mut Inventory) -> Result<(), String> {
    let source = run.dir.join(format!("{label}.lean"));
    let names = modules.iter().map(|m| format!("`{m}")).collect::<Vec<_>>().join(", ");
    let header = imports(modules.iter().cloned());
    fs::write(&source, format!("import Lean\n{header}\nset_option maxHeartbeats 0\n{BODY}\n#eval ZkHypotheses.inventory [{names}]\n"))
        .map_err(|e| format!("write hypothesis scanner: {e}"))?;
    let source = source.to_str().ok_or("hypothesis driver path is not UTF-8")?;
    let setup;
    let cmd = if let Some((module, corpus)) = staged {
        setup = run.dir.join(format!("{label}-setup.json"));
        fs::write(&setup, corpus_setup(module, &corpus.object)?)
            .map_err(|e| format!("write corpus import setup: {e}"))?;
        let setup = setup.to_str().ok_or("corpus setup path is not UTF-8")?;
        vec!["lake", "-d", formal, "env", "lean", "--setup", setup, source]
    } else {
        vec!["lake", "-d", formal, "env", "lean", source]
    };
    run.step(label, guard, &[], &cmd, Expect { text: Some("HYP_BATCH_DONE\t"), ..Expect::default() })?;
    let text = fs::read_to_string(run.dir.join(format!("{label}.log")))
        .map_err(|e| format!("read hypothesis batch: {e}"))?;
    output.collect(&text, modules)
}

fn json_string(s: &str) -> String {
    let mut quoted = String::from("\"");
    for ch in s.chars() {
        match ch {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            c if c < ' ' => { let _ = write!(quoted, "\\u{:04x}", c as u32); }
            c => quoted.push(c),
        }
    }
    quoted.push('"');
    quoted
}

/// Pin just the optional module's fresh artifact. A sparse LEAN_PATH root
/// would shadow the whole package. ModuleSetup.importArts overrides this name
/// alone, preserving the compiler's usual resolution for every dependency.
fn corpus_setup(module: &str, object: &Path) -> Result<String, String> {
    fn part(path: &Path) -> Result<String, String> {
        let s = path.to_str().ok_or("corpus artifact path is not UTF-8")?;
        Ok(json_string(s))
    }
    if !object.is_file() {
        return Err(format!("missing fresh corpus artifact: {}", object.display()));
    }
    let mut oleans = vec![part(object)?];
    let mut irs = Vec::new();
    let server = object.with_extension("olean.server");
    let private = object.with_extension("olean.private");
    if server.is_file() {
        oleans.push(part(&server)?);
    }
    if private.is_file() {
        if oleans.len() != 2 {
            return Err("corpus .olean.private is missing its .olean.server".into());
        }
        oleans.push(part(&private)?);
    }
    let ir_sig = object.with_extension("ir.sig");
    let ir = object.with_extension("ir");
    if ir_sig.is_file() {
        irs.push(part(&ir_sig)?);
    }
    if ir.is_file() {
        if irs.is_empty() {
            return Err("corpus .ir is missing its .ir.sig".into());
        }
        irs.push(part(&ir)?);
    }
    Ok(format!(r#"{{"name":"HypothesisCorpusDriver","isModule":false,"importArts":{{{}:[[{}],[{}]]}},"dynlibs":[],"plugins":[],"options":{{}}}}"#,
               json_string(module), oleans.join(","), irs.join(",")))
}

#[derive(Default)]
struct Root {
    reached: BTreeSet<(String, String)>,
    families: BTreeMap<String, BTreeSet<String>>,
    constructors: BTreeMap<String, String>,
    done: Option<(usize, usize)>,
}

fn root_log(text: &str, entries: &[[String; 3]]) -> Result<BTreeMap<String, Root>, String> {
    let mut roots: BTreeMap<_, _> = entries.iter().map(|[id, _, _]| (id.clone(), Root::default())).collect();
    for line in text.lines() {
        match line.split('\t').next().unwrap_or_default() {
            "HYP_REACH" => {
                let [_, id, owner, n] = cols(line)?;
                roots.get_mut(&id).ok_or("unknown reachability root")?.reached.insert((owner, n));
            }
            "HYP_ROOT_FAMILY" => {
                let [_, id, family, n] = cols(line)?;
                roots.get_mut(&id).ok_or("unknown family root")?.families.entry(family).or_default().insert(n);
            }
            "HYP_ROOT_CTOR" => {
                let [_, id, head, site] = cols(line)?;
                roots.get_mut(&id).ok_or("unknown constructor root")?.constructors.insert(head, site);
            }
            "HYP_ROOT_DONE" => {
                let [_, id, count, missing] = cols(line)?;
                let row = roots.get_mut(&id).ok_or("unknown production root footer")?;
                if row.done.replace((count.parse().map_err(|_| "invalid root size")?,
                                     missing.parse().map_err(|_| "invalid missing count")?)).is_some() {
                    return Err("duplicated production root footer".into());
                }
            }
            _ => {}
        }
    }
    for [id, owner, fqn] in entries {
        let root = &roots[id];
        if root.done.is_none() || !root.reached.contains(&(owner.clone(), fqn.clone())) {
            return Err(format!("production root {id} lost its expected owner or did not finish"));
        }
    }
    Ok(roots)
}

fn scan_roots(run: &mut Run, guard: Guard, formal: &str) -> Result<BTreeMap<String, Root>, String> {
    let roots: Vec<[String; 3]> = ROOTS.lines().skip(1).map(cols).collect::<Result<_, _>>()?;
    let mut terms = Vec::new();
    for [id, owner, fqn] in &roots {
        terms.push(format!("(\"{id}\", `{owner}, `{fqn})"));
    }
    let header = imports(roots.iter().map(|[_, m, _]| m.clone()));
    let path = run.dir.join("hypotheses-roots.lean");
    fs::write(&path, format!("import Lean\n{header}\nset_option maxHeartbeats 0\n{BODY}\n#eval ZkHypotheses.roots [{}]\n", terms.join(", ")))
        .map_err(|e| format!("write reachability scanner: {e}"))?;
    let source = path.to_str().ok_or("root driver path is not UTF-8")?;
    run.step("hypotheses-roots", guard, &[], &["lake", "-d", formal, "env", "lean", source],
             Expect { text: Some("HYP_ROOT_DONE\t"), ..Expect::default() })?;
    let log = fs::read_to_string(run.dir.join("hypotheses-roots.log"))
        .map_err(|e| format!("read root trace: {e}"))?;
    root_log(&log, &roots)
}

fn write_report(out: &Path, inv: &Inventory, complete: bool, roots: &BTreeMap<String, Root>) -> Result<(), String> {
    let complete = complete && inv.skipped.is_empty();
    let mut providers = "head\tmodule\tdeclaration\tkind\tresult\n".to_owned();
    for (head, rows) in &inv.producers {
        for [m, d, kind, ty] in rows {
            let _ = writeln!(providers, "{head}\t{m}\t{d}\t{kind}\t{ty}");
        }
    }
    let mut report = "module\ttheorem\tordinal\tbinder\tstructure\tknown_family\tnominal_support\tproduction_theorem_reachable\tproduction_nominal_provider\tproduction_constructor_site\tbinder_type\n".to_owned();
    let mut unresolved = "module\ttheorem\tordinal\tbinder\tbinder_type\n".to_owned();
    let mut skipped = "module\tdeclaration\tresource_limit\n".to_owned();
    let mut absent = BTreeMap::new();
    let mut families = BTreeMap::new();
    let mut found_in_roots = BTreeMap::new();
    for head in inv.producers.keys() {
        let ids = roots.iter().filter(|(_, root)| inv.named(head).any(|[m, n, _, _]|
            root.reached.contains(&(m.clone(), n.clone())))).map(|(id, _)| id.as_str())
            .collect::<Vec<_>>().join(",");
        found_in_roots.insert(head, ids);
    }
    for [m, thm, ordinal, binder, head, family, ty] in &inv.inputs {
        let n = inv.named(head).count();
        let status = if n > 0 { "NOMINAL_ONLY" } else if complete { "NO_NAMED_PRODUCER" } else { "UNKNOWN_PARTIAL_SCAN" };
        let reach = roots.iter().filter(|(_, r)| r.reached.contains(&(m.clone(), thm.clone())))
            .map(|(k, _)| k.as_str()).collect::<Vec<_>>().join(",");
        let named = found_in_roots.get(head).map(String::as_str).unwrap_or_default();
        let inline = roots.iter().filter_map(|(id,r)| r.constructors.get(head).map(|site| format!("{id}={site}")))
            .collect::<Vec<_>>().join(",");
        let _ = writeln!(report, "{m}\t{thm}\t{ordinal}\t{binder}\t{head}\t{family}\t{status}\t{reach}\t{named}\t{inline}\t{ty}");
        if n == 0 {
            *absent.entry(head).or_insert(0usize) += 1;
        }
        if family != "-" {
            *families.entry(family.as_str()).or_insert(0usize) += 1;
        }
    }
    for row in &inv.unknown {
        let _ = writeln!(unresolved, "{}", row.join("\t"));
    }
    for row in &inv.skipped {
        let _ = writeln!(skipped, "{}", row.join("\t"));
    }
    fs::write(out.join("hypothesis-skipped.tsv"), skipped).map_err(|e| e.to_string())?;
    fs::write(out.join("hypotheses.tsv"), report).map_err(|e| e.to_string())?;
    fs::write(out.join("hypothesis-producers.tsv"), providers).map_err(|e| e.to_string())?;
    fs::write(out.join("hypothesis-unresolved.tsv"), unresolved).map_err(|e| e.to_string())?;
    println!("zk lean STRUCTURE HYPOTHESES INFO (advisory, {} inventory): {} typed inputs, {} heads without named project producer in covered objects, {} unresolved/dependent inputs, {} unscanned declarations",
             if complete { "complete object" } else { "INCOMPLETE" }, inv.inputs.len(), absent.len(), inv.unknown.len(), inv.skipped.len());
    for (family, reason) in KNOWN_EMPTY {
        let count = families.get(family).copied().unwrap_or(0);
        println!("   {family}: {count} binder occurrences; PROVED UNINHABITED under {reason}");
    }
    for (name, root) in roots {
        let (total, missing) = root.done.unwrap_or_default();
        let counts = KNOWN_EMPTY.map(|(key, _)| (key, root.families.get(key).map_or(0, BTreeSet::len)));
        println!("   root {name}: {} closure, {total} visited, {missing} unavailable; {} hits {}, {} hits {}",
                 if missing == 0 { "compiled" } else { "INCOMPLETE" }, counts[0].0, counts[0].1, counts[1].0, counts[1].1);
    }
    Ok(())
}

/// Importing two unrelated executable modules can collide on `main` even
/// when each batch member only imports the executable through a dependency.
fn separate_batches<'a>(files: &'a BTreeMap<String, LeanFile>,
                        corpora: &BTreeMap<String, CorpusBuild>) -> BTreeSet<&'a str> {
    let mut requires_separate: BTreeSet<_> = files.iter()
        .filter(|(m, f)| f.declares_main || corpora.contains_key(*m))
        .map(|(m, _)| m.as_str()).collect();
    let mut dependents = BTreeMap::<&str, Vec<&str>>::new();
    for (m, f) in files {
        for imported in &f.imports {
            dependents.entry(imported.as_str()).or_default().push(m.as_str());
        }
    }
    let mut todo: Vec<_> = requires_separate.iter().copied().collect();
    while let Some(m) = todo.pop() {
        if let Some(users) = dependents.get(m) {
            todo.extend(users.iter().copied().filter(|user| requires_separate.insert(*user)));
        }
    }
    requires_separate
}

pub fn advisory(run: &mut Run, guard: Guard, formal: &str, files: &BTreeMap<String, LeanFile>,
                corpora: &BTreeMap<String, CorpusBuild>) {
    let mut all = Inventory::default();
    let mut complete = true;
    let isolated = separate_batches(files, corpora);
    let ordinary: Vec<_> = files.keys().filter(|m| !isolated.contains(m.as_str())).cloned().collect();
    let separate: Vec<_> = isolated.iter().map(|m| vec![(*m).to_owned()]).collect();
    for (i, group) in ordinary.chunks(BATCH_SIZE).chain(separate.iter().map(Vec::as_slice)).enumerate() {
        let label = format!("hypotheses-{:02}", i + 1);
        let staged = group.iter().find_map(|m| corpora.get(m).map(|c| (m.as_str(), c)));
        if let Some((_, corpus)) = staged {
            println!("zk lean hypothesis corpus uses {}", if corpus.declarations_only { "fresh declarations-only object" } else { "fresh full corpus object" });
        }
        if let Err(e) = input_batch(run, guard, formal, group, &label, staged, &mut all) {
            println!("zk lean hypotheses INCOMPLETE (advisory) in {label}: {e}");
            complete = false;
        }
    }
    let roots = scan_roots(run, guard, formal).unwrap_or_else(|e| {
        println!("zk lean hypothesis roots INCOMPLETE (advisory): {e}");
        BTreeMap::new()
    });
    if let Err(e) = write_report(&run.dir, &all, complete, &roots) {
        println!("zk lean hypothesis report INCOMPLETE (advisory): {e}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_nominal_candidate_and_an_axiom_are_not_witnesses() {
        let mut project = Inventory::default();
        let modules = vec!["ZK60Formal.Fixture".into()];
        let text = "HYP\tZK60Formal.Fixture\tF.t\t1\tc\tFSEnc\tFSEnc\tFSEnc X M Ch Q\n\
                    HYP\tZK60Formal.Fixture\tF.p\t2\tc\tChainEnc\tPItemChainEnc\tChainEnc (PItem X M) Q D\n\
                    PRODUCER\tZK60Formal.Fixture\tF.ax\tFSEnc\taxiom\tFSEnc X M Ch Q\n\
                    PRODUCER\tZK60Formal.Fixture\tF.code\tChainEnc\tclosed\tChainEnc Other Q D\n\
                    HYP_MODULE\tZK60Formal.Fixture\nHYP_BATCH_DONE\t1\t2\t0\n";
        project.collect(text, &modules).unwrap();
        assert_eq!(project.inputs.len(), 2);
        assert_eq!(project.named("FSEnc").count(), 0);
        assert_eq!(project.named("ChainEnc").next().unwrap()[3], "ChainEnc Other Q D");
        assert!(project.collect(&text.replace("DONE\t1\t2", "DONE\t1\t0"), &modules).is_err());
        assert!(project.collect(&text.replace("HYP_MODULE\tZK60Formal.Fixture\n", ""), &modules).is_err());
    }

    #[test]
    fn a_bounded_declaration_is_visible_and_invalidates_nominal_absence() {
        let mut project = Inventory::default();
        let modules = vec!["ZK60Formal.Fixture".into()];
        let text = "HYP\tZK60Formal.Fixture\tF.t\t1\tc\tFSEnc\tFSEnc\tFSEnc X M Ch Q\n\
                    HYP_DECL_UNKNOWN\tZK60Formal.Fixture\tF.big\theartbeat\n\
                    HYP_MODULE\tZK60Formal.Fixture\nHYP_BATCH_DONE\t1\t1\t1\n";
        project.collect(text, &modules).unwrap();
        assert_eq!(project.skipped.len(), 1);
        assert!(project.collect(&text.replace("DONE\t1\t1\t1", "DONE\t1\t1\t0"), &modules).is_err());
        let d = std::env::temp_dir().join(format!("zk-hypothesis-bounded-{}", std::process::id()));
        fs::create_dir_all(&d).unwrap();
        write_report(&d, &project, true, &BTreeMap::new()).unwrap();
        assert!(fs::read_to_string(d.join("hypotheses.tsv")).unwrap().contains("UNKNOWN_PARTIAL_SCAN"));
        assert!(fs::read_to_string(d.join("hypothesis-skipped.tsv")).unwrap().contains("F.big\theartbeat"));
        fs::remove_dir_all(d).unwrap();
    }

    #[test]
    fn roots_require_all_complete_envelopes_and_correct_owners() {
        let entries = [["r".into(), "ZK60Formal.Foo".into(), "ZK60.Foo.top".into()]];
        let text = "HYP_REACH\tr\tZK60Formal.Foo\tZK60.Foo.top\n\
                    HYP_ROOT_CTOR\tr\tF.C\tZK60.Foo.witness\n\
                    HYP_ROOT_FAMILY\tr\tFSEnc\tZK60.Foo.fixture\n\
                    HYP_ROOT_DONE\tr\t100\t2\n";
        let roots = root_log(text, &entries).unwrap();
        assert_eq!(roots["r"].done, Some((100, 2)));
        assert_eq!(roots["r"].constructors["F.C"], "ZK60.Foo.witness");
        assert_eq!(roots["r"].families["FSEnc"].len(), 1);
        assert!(root_log(&text.replace("ZK60Formal.Foo\t", "ZK60Formal.Other\t"), &entries).is_err());
        assert!(root_log(&text.replace("HYP_ROOT_DONE", "lost"), &entries).is_err());
    }

    #[test]
    fn batches_isolate_transitive_main_importers() {
        let file = |imports: &[&str], declares_main| LeanFile {
            path: "fixture.lean".into(), imports: imports.iter().map(|m| (*m).to_owned()).collect(),
            declares_main, eval_with_file_io: false,
        };
        let files = BTreeMap::from([
            ("A".into(), file(&[], true)),
            ("B".into(), file(&["A"], false)),
            ("C".into(), file(&["B", "D"], false)),
            ("D".into(), file(&[], false)),
        ]);
        assert_eq!(separate_batches(&files, &BTreeMap::new()), BTreeSet::from(["A", "B", "C"]));
    }

    #[test]
    fn import_setup_pins_only_the_fresh_corpus_object() {
        let d = std::env::temp_dir().join(format!("zk-hypothesis-object-{}", std::process::id()));
        let corpus = d.join("fresh with spaces.olean");
        fs::create_dir_all(&d).unwrap();
        assert!(corpus_setup("ZK60Formal.Cover", &corpus).is_err());
        fs::write(&corpus, "fresh").unwrap();
        let setup = corpus_setup("ZK60Formal.Cover", &corpus).unwrap();
        assert!(setup.contains(&format!("\"importArts\":{{\"ZK60Formal.Cover\":[[{}],[]]}}",
                                        json_string(corpus.to_str().unwrap()))));
        fs::write(corpus.with_extension("olean.private"), "private").unwrap();
        assert!(corpus_setup("ZK60Formal.Cover", &corpus).is_err());
        fs::write(corpus.with_extension("olean.server"), "server").unwrap();
        assert!(corpus_setup("ZK60Formal.Cover", &corpus).unwrap().contains(".olean.server"));
        assert_eq!(json_string("a\"\\\n"), "\"a\\\"\\\\\\u000a\"");
        fs::remove_dir_all(d).unwrap();
    }
}
