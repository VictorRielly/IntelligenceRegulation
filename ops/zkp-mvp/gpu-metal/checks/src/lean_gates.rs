//! Consume independently read `.olean` exports. This detects duplicate fully
//! qualified names even when importing a combined environment succeeds.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use super::lean_source::LeanFile;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CompilerArtifact {
    Equation,
    Congruence,
    MainMatcher,
}

impl CompilerArtifact {
    fn from_wire(field: &str) -> Result<Option<Self>, String> {
        match field {
            "source" | "other" => Ok(None),
            "equation" => Ok(Some(Self::Equation)),
            "congruence" => Ok(Some(Self::Congruence)),
            "main-matcher" => Ok(Some(Self::MainMatcher)),
            _ => Err(format!("unknown Lean export provenance {field:?}")),
        }
    }
}

#[derive(Default)]
pub struct Declarations {
    modules: BTreeSet<String>,
    by_name: BTreeMap<String, BTreeSet<String>>,
    by_base: BTreeMap<String, BTreeSet<String>>,
    exported_by_module: BTreeMap<String, BTreeSet<String>>,
    compiler_artifacts: BTreeMap<String, BTreeMap<String, CompilerArtifact>>,
}

fn decode_hex(value: &str) -> Result<String, String> {
    fn digit(ch: u8) -> Option<u8> {
        match ch {
            b'0'..=b'9' => Some(ch - b'0'),
            b'a'..=b'f' => Some(ch - b'a' + 10),
            _ => None,
        }
    }
    if value.is_empty() || value.len() % 2 != 0 {
        return Err("malformed Lean name hex length".into());
    }
    let bytes: Option<Vec<u8>> = value.as_bytes().chunks_exact(2)
        .map(|p| Some(digit(p[0])? * 16 + digit(p[1])?)).collect();
    String::from_utf8(bytes.ok_or("malformed Lean name hex")?)
        .map_err(|e| format!("non-UTF-8 Lean declaration name: {e}"))
}

impl Declarations {
    pub fn read_batch(&mut self, path: &Path, expected: &[String]) -> Result<(), String> {
        let body = fs::read_to_string(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let expected: BTreeSet<_> = expected.iter().map(String::as_str).collect();
        let mut batch = BTreeSet::new();
        for line in body.lines() {
            if let Some(module) = line.strip_prefix("ZKLEAN_MODULE\t") {
                if !expected.contains(module) || !batch.insert(module) || !self.modules.insert(module.to_owned()) {
                    return Err(format!("unexpected or repeated Lean metadata module {module} in {}", path.display()));
                }
            } else if let Some(record) = line.strip_prefix("ZKLEAN_NAME\t") {
                let mut fields = record.split('\t');
                let module = fields.next().filter(|m| batch.contains(m))
                    .ok_or_else(|| format!("Lean declaration appeared before its module in {}", path.display()))?;
                let name = decode_hex(fields.next().ok_or("missing Lean declaration name")?)?;
                let base = decode_hex(fields.next().ok_or("missing Lean declaration base name")?)?;
                let artifact = CompilerArtifact::from_wire(fields.next().ok_or("missing Lean export provenance")?)?;
                if fields.next().is_some() {
                    return Err(format!("invalid Lean declaration record in {}", path.display()));
                }
                if !self.exported_by_module.entry(module.to_owned()).or_default().insert(name.clone()) {
                    return Err(format!("Lean module {module} emitted declaration {name} twice"));
                }
                if let Some(kind) = artifact {
                    self.compiler_artifacts.entry(name.clone()).or_default().insert(module.to_owned(), kind);
                }
                self.by_base.entry(base).or_default().insert(name.clone());
                self.by_name.entry(name).or_default().insert(module.to_owned());
            }
        }
        if batch != expected {
            return Err(format!("incomplete Lean metadata in {}: missing {:?}", path.display(), expected.difference(&batch).collect::<Vec<_>>()));
        }
        Ok(())
    }

    pub fn check(&self, files: &BTreeMap<String, LeanFile>, base_report: &Path) -> Result<Vec<String>, String> {
        let mut full_collisions = Vec::new();
        let mut artifact_repetitions = 0;
        let mut artifact_report = String::from("kind\tqualified name\tmodule\tfile\n");
        let mut short_collisions = 0;
        let mut short_report = String::from("base name\tqualified name\tmodule\tfile\n");
        let path_of = |m: &str| files.get(m).expect("inventoried source").path.display();
        let is_corpus = |m: &str| !m.starts_with("ZK60Formal.Lib.") && files.get(m).is_some_and(|f| f.declares_main);
        for (name, modules) in &self.by_name {
            if modules.len() < 2 {
                continue;
            }
            // Independently executed root corpus mains are not a library API.
            let standalone_main = name == "main" && modules.iter().all(|m| is_corpus(m));
            if standalone_main {
                continue;
            }
            // Every exporting file needs independent positive provenance for
            // the same artifact class. One source binder defeats the exception.
            let artifact = self.compiler_artifacts.get(name).and_then(|owners| {
                let kind = *owners.values().next()?;
                modules.iter().all(|m| owners.get(m) == Some(&kind)
                    && (kind != CompilerArtifact::MainMatcher || is_corpus(m))).then_some(kind)
            });
            if let Some(kind) = artifact {
                artifact_repetitions += 1;
                for module in modules {
                    artifact_report.push_str(&format!("{kind:?}\t{name:?}\t{module}\t{}\n", path_of(module)));
                }
                continue;
            }
            let declarations = modules.iter().map(|m| format!("{m} ({})", path_of(m))).collect::<Vec<_>>();
            full_collisions.push(format!("duplicate Lean declaration {name}: {}", declarations.join(", ")));
        }
        if artifact_repetitions != 0 {
            let path = base_report.with_extension("artifacts.tsv");
            fs::write(&path, artifact_report).map_err(|e| format!("write {}: {e}", path.display()))?;
            println!("zk lean names: {artifact_repetitions} repeated compiler artifacts (report {})", path.display());
        }
        for (base, names) in &self.by_base {
            if names.len() < 2 {
                continue;
            }
            short_collisions += 1;
            for name in names {
                for module in &self.by_name[name] {
                    short_report.push_str(&format!("{base:?}\t{name:?}\t{module}\t{}\n", path_of(module)));
                }
            }
        }
        fs::write(base_report, short_report).map_err(|e| format!("write {}: {e}", base_report.display()))?;
        println!("zk lean names: {} distinct qualified exports; {short_collisions} shared base names (report {})",
                 self.by_name.len(), base_report.display());
        if !full_collisions.is_empty() {
            return Err(full_collisions.join("\n"));
        }

        let mut witnesses = Vec::new();
        let mut missing = Vec::new();
        for (module, names) in &self.exported_by_module {
            let Some(suffix) = module.strip_prefix("ZK60Formal.Lib.") else { continue };
            if suffix == "NonVacuity" || names.is_empty() {
                continue;
            }
            let namespace = format!("ZK60.Lib.{suffix}");
            for item in ["nonVacuitySpec", "nonVacuity"] {
                let required = format!("{namespace}.{item}");
                if !names.contains(&required) {
                    missing.push(format!("{}: component must export {required} in its own module", path_of(module)));
                }
            }
            witnesses.push(module.clone());
        }
        if !missing.is_empty() {
            return Err(missing.join("\n"));
        }
        Ok(witnesses)
    }
}

/// The exports check establishes ownership. Lean now checks that each
/// witness has the actual support predicate over that module's exact spec.
pub fn witness_driver(modules: &[String]) -> String {
    let mut out = String::from("import ZK60Formal.Lib.NonVacuity\n");
    for module in modules {
        out.push_str(&format!("import {module}\n"));
    }
    for module in modules {
        let suffix = module.strip_prefix("ZK60Formal.Lib.").expect("component module");
        let ns = format!("ZK60.Lib.{suffix}");
        out.push_str(&format!("\nexample : ZK60.Lib.NonVacuityWitness {ns}.nonVacuitySpec :=\n  {ns}.nonVacuity\n"));
    }
    out.push_str(&format!("\n#eval IO.println \"ZKLEAN NONVACUITY OK: {} owned, typed witnesses\"\n", modules.len()));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn export(d: &mut Declarations, module: &str, name: &str, base: &str) {
        d.by_name.entry(name.into()).or_default().insert(module.into());
        d.by_base.entry(base.into()).or_default().insert(name.into());
        d.exported_by_module.entry(module.into()).or_default().insert(name.into());
    }

    fn fixture_file(name: &str, declares_main: bool) -> LeanFile {
        LeanFile { path: format!("{name}.lean").into(), imports: Vec::new(), declares_main, eval_with_file_io: false }
    }

    #[test]
    fn declaration_wire_encoding_is_unambiguous_and_checked() {
        assert_eq!(decode_hex("412e62").unwrap(), "A.b");
        assert_eq!(decode_hex("c2ab610962c2bb").unwrap(), "«a\tb»");
        assert!(decode_hex("42q0").is_err());
        assert!(decode_hex("ff").is_err());
    }

    #[test]
    fn witness_driver_points_to_the_exact_module_contract() {
        let src = witness_driver(&["ZK60Formal.Lib.Fold.Sparse".into()]);
        assert!(src.contains("import ZK60Formal.Lib.Fold.Sparse"));
        assert!(src.contains("NonVacuityWitness ZK60.Lib.Fold.Sparse.nonVacuitySpec :=\n  ZK60.Lib.Fold.Sparse.nonVacuity"));
    }

    #[test]
    fn same_qualified_name_fails_but_distinct_qualified_names_are_reported() {
        let mut d = Declarations::default();
        let sources = BTreeMap::from([
            ("ZK60Formal.A".into(), fixture_file("A", false)),
            ("ZK60Formal.B".into(), fixture_file("B", false)),
        ]);
        let report = std::env::temp_dir().join(format!("zk-lean-name-fixture-{}.tsv", std::process::id()));
        export(&mut d, "ZK60Formal.A", "ScopeA.shared", "shared");
        export(&mut d, "ZK60Formal.B", "ScopeB.shared", "shared");
        assert!(d.check(&sources, &report).is_ok());
        let contents = fs::read_to_string(&report).unwrap();
        assert!(contents.contains("ScopeA.shared") && contents.contains("ScopeB.shared"));
        export(&mut d, "ZK60Formal.B", "ScopeA.shared", "shared");
        let err = d.check(&sources, &report).unwrap_err();
        assert!(err.contains("duplicate Lean declaration ScopeA.shared"));
        assert!(err.contains("A.lean") && err.contains("B.lean"));
        fs::remove_file(report).unwrap();
    }

    #[test]
    fn compiler_exemptions_need_positive_provenance_on_every_export() {
        let a = "ZK60Formal.A";
        let b = "ZK60Formal.B";
        let fixtures = [
            ("Step.eq_1", "eq_1", CompilerArtifact::Equation),
            ("Step.congr_simp", "congr_simp", CompilerArtifact::Congruence),
            ("main.match_1", "match_1", CompilerArtifact::MainMatcher),
        ];
        let mut d = Declarations::default();
        for (name, base, kind) in fixtures {
            export(&mut d, a, name, base);
            export(&mut d, b, name, base);
            d.compiler_artifacts.insert(name.into(), BTreeMap::from([(a.into(), kind), (b.into(), kind)]));
        }
        let mut sources = BTreeMap::from([(a.into(), fixture_file(a, true)), (b.into(), fixture_file(b, true))]);
        let report = std::env::temp_dir().join(format!("zk-lean-artifact-fixture-{}.tsv", std::process::id()));
        assert!(d.check(&sources, &report).is_ok());
        let artifacts = fs::read_to_string(report.with_extension("artifacts.tsv")).unwrap();
        assert!(fixtures.iter().all(|(name, _, _)| artifacts.contains(name)));
        d.compiler_artifacts.get_mut("Step.eq_1").unwrap().remove(b);
        assert!(d.check(&sources, &report).unwrap_err().contains("duplicate Lean declaration Step.eq_1"));
        sources.get_mut(b).unwrap().declares_main = false;
        assert!(d.check(&sources, &report).unwrap_err().contains("duplicate Lean declaration main.match_1"));
        fs::remove_file(report.with_extension("artifacts.tsv")).unwrap();
        fs::remove_file(report).unwrap();
    }

    #[test]
    fn a_component_must_own_both_the_spec_and_the_witness() {
        let mut d = Declarations::default();
        let module = "ZK60Formal.Lib.Test";
        let sources = BTreeMap::from([(module.into(), fixture_file("Lib/Test", false))]);
        let report = std::env::temp_dir().join(format!("zk-lean-witness-fixture-{}.tsv", std::process::id()));
        export(&mut d, module, "ZK60.Lib.Test.component", "component");
        assert!(d.check(&sources, &report).unwrap_err().contains("nonVacuitySpec"));
        export(&mut d, module, "ZK60.Lib.Test.nonVacuitySpec", "nonVacuitySpec");
        assert!(d.check(&sources, &report).unwrap_err().contains("nonVacuity"));
        export(&mut d, module, "ZK60.Lib.Test.nonVacuity", "nonVacuity");
        assert_eq!(d.check(&sources, &report).unwrap(), [module]);
        fs::remove_file(report).unwrap();
    }
}
