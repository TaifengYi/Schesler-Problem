# Verification record

**21 December 2026** · Lean 4.37.1 · Mathlib v4.37.1

The original definitions and the seven-argument reduction are unchanged. The new theorem `Schesler.Circle.full_solution` has exactly the existential conclusion of `Schesler.Circle.full_reduction`. Every geometric argument has a closed proof. The positive-rank theorem `Schesler.Circle.extension_unconditional` likewise discharges the hypotheses of `extension_formula`.

| Check on the packaged sources | Result | Record |
| --- | --- | --- |
| Clean default Lake build | Completed with zero warnings | [Build](checks/Build.txt) |
| Original Lean axiom audit | 104 of 104 passed | [Audit](checks/Audit.txt) |
| Additional Lean axiom audit | 47 of 47 passed | [GeometryAudit](checks/GeometryAudit.txt) |
| Fresh kernel replay over imported dependencies | 99 local modules and 4,067 unique declaration names | [Replay](checks/Replay.txt) |
| Statement-only challenge build | 104 deliberate placeholders | [ChallengeBuild](checks/ChallengeBuild.txt) |
| con-ron in verified comparison mode | 114 of 114 targets justified, 35,160 declarations accepted on the solution side | [ExtendedComparison](checks/ExtendedComparison.txt) |

Both axiom audits report exactly `propext`, `Classical.choice` and `Quot.sound` for each listed theorem. In particular, this holds for the seven individual proofs, `seven_inputs`, `all_degrees_unconditional`, `extension_unconditional`, `rank_two_solution`, `full_solution`, `strict_descent`, `missed_countable`, `missed_null` and `both_dense`.

## Reproduce the checks

Use a clean extraction of the archive. From the directory containing `lakefile.toml`, check the manifest and build with the pinned toolchain.

```sh
sha256sum --check SHA256SUMS
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean GeometryAudit.lean
lake env lean Replay.lean
```

The first two Lean scripts independently report dependencies of the selected theorems. The last script imports Geometry and Lean's replay facility. It rejects any local axiom, proof hole or import of Challenge in the proof closure. It then replays the local declarations against a fresh kernel environment with the external dependencies loaded.

For comparison against the statement side, also run

```sh
lake build Challenge
lake env python3 verify_extended.py
```

Python 3, `leanexport` and `con-ron` must be available. The script uses only the Python standard library. The default Lake build intentionally excludes the statement-side module. Its 104 expected warnings concern the original target statements.

## What the extended comparison checks

[comparator.json](comparator.json) lists the original 104 targets for Challenge and Solution. [verify_extended.py](verify_extended.py) keeps that list intact and adds the following ten goals in an isolated temporary module importing only Challenge.

| Count | Additional goals in the Schesler namespace |
| --- | --- |
| 7 | `brown_input`, `Circle.lift_all`, `graph_wreath`, `central_action`, `f_index`, `sigma_index`, `comparison_input` |
| 1 | `seven_inputs` |
| 2 | `Circle.extension_unconditional`, `Circle.full_solution` |

The script supplies only the ten statements on the comparison side. It exports both sides separately and invokes `con-ron --verified --jobs=4 --compare ExtendedChallenge.ndjson Geometry.ndjson`. The statement-side placeholders generate deliberate warnings. The checker requires actual proofs in the solution export. The other direct corollaries in Geometry are included in the Lean audits and kernel replay. Their separate names are outside this 114-target comparison.

## Provenance and limits

- The baseline matches commit `0459cd497b8ac18b56ccdfe8db5b144f64044854` of the source project. The SHA-256 values for Solution and Challenge remain `7ed27f5ab322957cb2c5bccfc8d1d2016455cb712535070017b052e1ae754118` and `335d4c5a3be829e75d62f14b9410a510f80e6371eb3558f6b22285d751841d42`.
- Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36` and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` were used. The project build directory was empty at the start. Lake used local path overrides for the pinned dependency checkouts and the Mathlib cache. The archive contains canonical dependency references. A fresh network fetch was not tested.
- The original comparator configuration is preserved. The extended comparison was run directly with con-ron in verified mode. No new registry submission, sandboxed registry verdict or independent human mathematical review is claimed.
- The separate general statement called `DiscreteInput` in the older reduction is outside the seven inputs. Its application to the fixed-cut example is bypassed in [FixedCut.lean](FixedCut.lean). The geometric conventions and the exact scope of both constructions are described in [PROOF_GUIDE.md](PROOF_GUIDE.md).
