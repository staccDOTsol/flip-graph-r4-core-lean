# Flip Graph R4 · P0 gate

**Local verification passed on 2026-12-30.** `python3 -I -B ci/verify.py` exited 0 in 143.09 seconds on arm64 macOS. All 223 theorem records matched, with no Lean warnings or errors. All 11 strict checksum checks passed both before and after the build.

- V2 baseline `451a31c5651ac6c77f4f176b13fd30bd73376cc9`
- Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`
- Lean source SHA-256 `ea1df9cba53a4a6927ed26328d4702218f9c269ef91f54eaac63937111da4042`
- Temporary disk usage peaked at **4,583,424 allocated bytes** in 20 ms samples, below the 30 MB limit. The build files totaled 4,573,677 bytes at probe completion. The temporary directory was empty after exit.

The audit recorded three stale checksums at `b26d1d3`. All six entries shipped at V2 passed strict verification before this backfill. The Lean proof is unchanged. The expanded manifest covers all 11 repository files other than the manifest itself.

## Compiled inventory

Lean 4.37.1 compiled the source with `-DautoImplicit=false -DwarningAsError=true`. The module contains **223 theorem records** across 20 public declarations, 13 private declarations and 190 generated helpers. The contract pins the source digest and the exact transitive axiom set of each theorem.

| Transitive axioms | Theorems |
| --- | ---: |
| None | 71 |
| `propext` | 14 |
| `propext`, `Classical.choice` | 111 |
| `propext`, `Quot.sound` | 3 |
| `propext`, `Classical.choice`, `Quot.sound` | 24 |

V2 checks 684 original pairs and 36 extended queries, 252 cells and a 20-term lifting obstruction. The path result assumes the formal `FlipStep` conditions. Real convex-hull coverage and geometric disconnectedness remain outside the proof. No companion program ships in this checkout. The gate does not run the separate scratch generators.

## Failure checks

Ten checks in a disposable copy each exited 1. The gate rejected an extra argument, duplicate, missing and malformed checksum rows, an unlisted Lean file, a duplicate JSON key and a forbidden axiom. The old V1 proof failed with both the V2 manifest and a regenerated manifest. Removing only `Classical.choice` from the contract for `liftDual_verified` also failed after recompilation. Lean reported both `propext` and `Classical.choice`.

## Workflow scope

The workflow uses a self-hosted runner, read-only contents permission and a pinned checkout with credential persistence disabled. It runs on pushes, same-repository pull requests and manual dispatches. Fork pull requests are excluded. The YAML parsed locally and all four shell steps passed `bash -n` and ShellCheck. The local toolchain step found Lean 4.37.1 on `PATH` and bypassed package installation.

No push, runner registration, fork approval policy change or GitHub Actions run was performed. Hosted status and annotations remain unverified.
