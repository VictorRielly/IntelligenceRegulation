"""Compile the release encoder's real selector for each CPU, Metal and CUDA feature combination."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile


def method_parts(source):
    prefix, method = source.split("impl WideBackendMode {\n", 1)
    select, rest = method.split("    pub fn resolve(", 1)
    return prefix, select, rest


def reviewed_selector(original, candidate):
    old_prefix, old, old_rest = method_parts(original)
    prefix, selected, rest = method_parts(candidate)
    if old_prefix != prefix or old_rest != rest:
        raise ValueError("encoder changes outside the approved from_env selector need a separate source review")
    if old == selected or "cfg!(" not in selected:
        raise ValueError("the Metal-only capability guard is missing")


def exercise(source, directory):
    # Only the host's generic GPU switch and error type are stand-ins. Both selector methods come from the source under test.
    start = source.index("#[derive(", source.index("/// Runtime selector for W16B6B"))
    end = source.index("    pub fn forward_rows(", start)
    actual = source[start:end] + "}\n"
    host = """
mod gpu {
    pub fn enabled() -> bool {
        cfg!(any(feature="gpu-metal", feature="gpu-cuda")) && std::env::var("HL_GPU").as_deref() == Ok("1")
    }
}
#[derive(Debug)]
pub struct WideEncodeError;
impl WideEncodeError { fn new(_: String) -> Self { Self } }
fn main() {
    println!("{:?}", WideBackendMode::from_env().unwrap());
}
"""
    cases = {}
    with tempfile.TemporaryDirectory(dir=directory) as temp:
        root = Path(temp)
        rust = root / "selector.rs"
        rust.write_text(actual + host)
        for name, features in (("cpu", ()), ("metal", ("gpu-metal",)), ("cuda", ("gpu-cuda",)),
                               ("cuda_and_metal", ("gpu-cuda", "gpu-metal"))):
            binary = root / name
            cmd = ["rustc", "--edition=2021", str(rust), "-o", str(binary)]
            for feature in features:
                cmd.extend(["--cfg", f'feature="{feature}"'])
            subprocess.run(cmd, check=True)
            count = 0
            for active in ("0", "1"):
                for required in ("0", "1"):
                    for setting in (None, "metal", "cpu", "cpu-par"):
                        env = dict(os.environ, HL_GPU=active, HL_GPU_REQUIRED=required)
                        env.pop("HL_B6B_WIDE_NTT", None)
                        if setting is not None:
                            env["HL_B6B_WIDE_NTT"] = setting
                        selected = subprocess.check_output([binary], env=env, text=True).strip()
                        expected = "CpuSequential"
                        if setting == "cpu-par":
                            expected = "CpuParallel"
                        elif setting != "cpu" and name == "metal" and active == "1":
                            expected = "Metal"
                        if selected != expected:
                            raise ValueError(f"{name}/{active}/{required}/{setting} selected {selected}, expected {expected}")
                        count += 1
            cases[name] = count
    return {"compiled_selector_sha256": sha256(actual.encode()).hexdigest(), "passing_cases": cases,
            "scope": "Extracted release selector compiled for four feature sets; CUDA device execution untested"}
