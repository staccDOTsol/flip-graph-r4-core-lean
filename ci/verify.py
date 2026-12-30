"""Verify the standalone V2 proof from the checkout root with python3 -I -B."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


VERSION = "4.37.1"
PIN = f"leanprover/lean4:v{VERSION}"
SOURCE = "FlipGraphR4Core.lean"
CONTRACT = "ci/contract.json"
MANIFEST = Path("SHA256SUMS.txt")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

# V2 ships just one proof and no companion programs. Adding a source requires
# an explicit build/check here, even if its checksum has already been added.
FILES = {
    SOURCE, CONTRACT, "ci/verify.py", "lean-toolchain",
    ".github/workflows/lean-and-companion-ci.yml", ".github/FUNDING.yml",
    "README.md", "CHANGELOG.md", "LICENSE", "NEXT_STEP_RESULT_V2.md", "P0_FIX_RESULT.md",
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate key: {key}")
        result[key] = value
    return result


def checkout_files(directory):
    for path in directory.iterdir():
        if path == Path(".git"):
            continue
        require(not path.is_symlink(), f"unexpected symlink: {path}")
        if path.is_dir():
            yield from checkout_files(path)
        else:
            require(path.is_file(), f"not a regular file: {path}")
            yield str(path)


def integrity():
    drift = set(checkout_files(Path("."))) ^ (FILES | {str(MANIFEST)})
    require(not drift, f"missing or unexpected files: {sorted(drift)}")
    raw = MANIFEST.read_bytes()
    listed = set()
    for line in raw.decode("ascii").splitlines(keepends=True):
        row = re.fullmatch(r"[0-9a-f]{64}  (.+)\n", line)
        require(row and row[1] in FILES, f"invalid checksum line: {line!r}")
        require(row[1] not in listed, f"duplicate checksum: {row[1]}")
        listed.add(row[1])
    require(listed == FILES, f"missing checksums: {sorted(FILES - listed)}")
    sha = ["shasum", "-a", "256"] if sys.platform == "darwin" else ["sha256sum"]
    subprocess.run([*sha, "--check", "--strict", str(MANIFEST)], check=True)
    return raw


def read_contract(source):
    contract = json.loads(Path(CONTRACT).read_bytes(), object_pairs_hook=unique)
    require(contract.keys() == {"source_sha256", "proofs", "smoke"}, "invalid contract keys")
    require(contract["smoke"] == [], "V2 has no companion executables")
    # A different proposition can have the same name and axiom set. Require
    # independent review of the proof bytes when refreshing the manifest.
    require(hashlib.sha256(source).hexdigest() == contract["source_sha256"],
            f"{SOURCE} differs from the reviewed contract")
    # This standalone source uses ordinary line and non-nested block comments.
    code = re.sub(r"/-.*?-/|--[^\n]*", " ", source.decode("utf-8"), flags=re.S)
    banned = re.search(r"\b(import|sorry|sorryAx|admit|native_decide|axiom|unsafe)\b", code)
    if banned:
        raise SystemExit(f"forbidden Lean token: {banned[0]}")
    require(not re.search(r"\bset_option\b(?!\s+maxHeartbeats\s+[1-9]\d*\s+in\b)", code),
            "only scoped positive maxHeartbeats overrides are permitted")
    require(contract["proofs"].keys() == {SOURCE}, "wrong module inventory")
    expected = contract["proofs"][SOURCE]
    require(isinstance(expected, dict) and expected, "empty theorem inventory")
    for name, axioms in expected.items():
        require(isinstance(axioms, list) and len(axioms) == len(set(axioms))
                and set(axioms) <= STANDARD, f"invalid axiom contract for {name}")
    return expected


# Query the freshly compiled module, including private and generated theorems.
# The proof's own #print commands cover only selected public results.
PROBE = r"""import Lean
import FlipGraphR4Core
open Lean

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `FlipGraphR4Core | throwError "missing module"
  let data := env.header.moduleData[idx.toNat]!
  for dep in data.imports do
    unless dep.module == `Init do throwError "unexpected import {dep.module}"
  let mut rows : Array Json := #[]
  for name in data.constNames do
    let info ← getConstInfo name
    if info.isUnsafe then throwError "unsafe declaration {name}"
    if let .axiomInfo _ := info then throwError "custom axiom {name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"
    if let .thmInfo _ := info then
      rows := rows.push (toJson (name.toString, axs.map fun a => a.toString))
  IO.FS.writeFile "observed.json" (Json.arr rows).compress
"""


def compile_and_check(build, source, expected):
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN, TMPDIR=str(build))
    version = subprocess.check_output(["lean", "--short-version"], cwd=build, env=env,
                                      text=True, timeout=30).strip()
    require(version == VERSION, f"expected Lean {VERSION}, got {version}")
    print(f"Compiling {SOURCE} with Lean {version}", flush=True)
    lean = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
    (build / SOURCE).write_bytes(source)
    subprocess.run([*lean, "-o", "FlipGraphR4Core.olean", SOURCE],
                   cwd=build, env=env, check=True, timeout=1200)
    (build / "Probe.lean").write_text(PROBE, encoding="utf-8")
    subprocess.run([*lean, "Probe.lean"], cwd=build, env=env, check=True, timeout=240)
    observed = unique(json.loads((build / "observed.json").read_bytes()))
    require(observed.keys() == expected.keys(),
            f"theorem inventory mismatch: missing {sorted(expected.keys() - observed.keys())}, "
            f"unexpected {sorted(observed.keys() - expected.keys())}")
    for name, actual in observed.items():
        require(sorted(actual) == sorted(expected[name]),
                f"{name}: expected {expected[name]}, observed {actual}")
    size = sum(path.stat().st_size for path in build.rglob("*") if path.is_file())
    require(size < 30_000_000, f"temporary files reached {size} bytes")
    print(f"Matched {len(observed)} theorems and their exact axiom sets, {size} temporary bytes",
          flush=True)


def main():
    require(len(sys.argv) == 1 and sys.flags.isolated and sys.dont_write_bytecode,
            "usage: python3 -I -B ci/verify.py")
    require(Path(__file__).resolve() == Path.cwd() / "ci/verify.py", "run from checkout root")
    before = integrity()
    try:
        require(Path("lean-toolchain").read_bytes() == (PIN + "\n").encode(), "wrong Lean pin")
        source = Path(SOURCE).read_bytes()
        expected = read_contract(source)
        with tempfile.TemporaryDirectory(prefix="flip-graph-") as temp:
            compile_and_check(Path(temp).resolve(), source, expected)
    finally:
        require(integrity() == before, "checksum manifest changed during verification")


if __name__ == "__main__":
    main()
