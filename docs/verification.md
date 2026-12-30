# Verification of the spherical Riesz development

This record covers the files identified by [SHA256SUMS](SHA256SUMS). The build started with an empty project build directory and used the compiled dependencies for the revisions in [lake-manifest.json](../lake-manifest.json). No compiled project module was taken from the earlier development.

| Component | Revision |
| --- | --- |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Project library | `C27Core`, `C27AuxLiou`, `C27AuxPeriodBase`, `C27AuxPeriod`, `Riesz` |

## Reproduce

Use the pinned Lean toolchain and run these commands at the repository root. The checksum command checks the distributed source and PDF before rebuilding. Typesetting the paper again can change its PDF metadata.

```bash
sha256sum -c docs/SHA256SUMS
lake exe cache get
python3 tools/verify.py
```

The [driver](../tools/verify.py) runs `lake build Riesz` and invokes Lean on [Main.lean](../Main.lean) with warnings treated as errors. It checks the names and reported axioms in order, then repeats the check for `RieszCheck.sharp` and `RieszCheck.exists_comparable`. A successful run ends with `REPLAY_OK missed=0`. The original core source is preserved byte for byte. Its build emits 190 nonfatal warnings about unused hypotheses or tactics, suggested simplifications and deprecated names. The axiom queries and the replay tool run with warnings treated as errors. The core file is large. Lake may spend time indexing references after the proof object has been written.

## Results on 30 December 2026

| Check | Result |
| --- | --- |
| Queries in Main.lean | 1,085 distinct declarations passed |
| Explicit unit-sphere statements | Both passed |
| Distinct project declarations in five modules | 10,689 |
| Logical declarations checked as roots | 10,674 |
| Compiler-generated recursion helpers | 15, unreachable from the logical roots |
| Declarations reached including library dependencies | 86,216 |
| Unsafe or partial dependencies of the logical roots | 0 |
| Axioms reached | `propext`, `Classical.choice`, `Quot.sound` |
| Missing logical declarations after kernel replay | 0 |

The [replay program](../tools/Replay.lean) reads the declarations of each module, including private declarations. It checks that repeated theorem names have identical types and proofs. The generated equation theorem `UnitAddTorus.mFourierCoeff.eq_1` occurs twice and is counted once. The program excludes compiler-generated `._unsafe_rec` helpers as roots only after identifying their safe parent definitions. Encountering any such helper as a dependency would fail the check.

The program follows dependencies of types, values and recursor rules, rejects project axioms and any unapproved transitive axiom, and calls `Lean.Environment.replay` in a separate environment initialized with Mathlib. It then checks that every logical declaration is present in the kernel environment. The program's own `unsafe def main` is a standalone inspection tool. No proof imports it.

## Scope

The four proof modules use Mathlib and each other. No additional project, research lemma supplied as an axiom, or external numerical certificate is needed. Lean and the pinned library environment are part of the verification basis. Replaying the project does not rebuild the library. The [statement index](statements.md) explains the comparison with the manuscript, including independent proofs of four auxiliary results.
