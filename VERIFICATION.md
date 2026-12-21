# Verification record

**21 December 2026** · Lean 4.37.1 · Mathlib v4.37.1

The proof uses the Lean files at [1142dc4119c048f5a8f48155440ebca2e70546c8](https://github.com/TaifengYi/Schesler-Problem/commit/1142dc4119c048f5a8f48155440ebca2e70546c8). The manuscript, this record and the checksums are distributed alongside those sources. Use the complete archive or the repository revision that contains this record for the checksum commands.

## What was verified

[Challenge.lean](Challenge.lean) specifies two theorems independently of the proof. The configured proof module is [Geometry.lean](Geometry.lean).

- `Schesler.Circle.extension_unconditional` gives the structural conclusions and both all-degree formulas for every positive rank. The witnesses are the constructed group and its projection. There is no geometric premise.
- `Schesler.Circle.full_solution` requires the same properties in rank two and all three answers on the same group. The proof pairs `Circle.manuscript_properties` and `Circle.all_degrees_unconditional` with `Circle.rank_two_solution` on `Circle.G 2`.

| Check | Local result | Log |
| --- | --- | --- |
| Project source checks | 118 Lean files with module headers, maximum 9,940 lines | [Source](checks/Source.txt) |
| Clean default build | 110 local modules, no warnings | [Build](checks/Build.txt) |
| Axiom reports | 104 original, 88 geometric and concluding, 10 companion declarations | [Original](checks/Audit.txt), [Geometry](checks/GeometryAudit.txt), [Companion](paper/CompanionAudit.txt) |
| Kernel replay through Geometry | 110 modules and 4,503 distinct declaration names | [Replay](checks/Replay.txt) |
| Kernel replay including Paper | 111 modules and 4,544 distinct declaration names | [Companion replay](paper/CompanionReplay.txt) |
| Proof dependencies | 22 selected steps for the general theorem, 25 for the combined theorem, plus six companion checks | [Dependencies](checks/ProofRoutes.txt) |
| Two independent statement files | 2 and 104 intentional placeholders | [Statement builds](checks/ChallengeBuild.txt) |
| con-ron verified comparison, default | 2/2 justified, 30,403 solution declarations accepted | [Default](checks/PrimaryComparison.txt) |
| Historical comparison | 104/104 justified | [Historical](checks/LegacyComparison.txt) |
| Extended comparison | 114/114 justified, 35,592 solution declarations accepted | [Extended](checks/ExtendedComparison.txt) |

The lists overlap. The extended set includes the two default targets. All 202 axiom reports list exactly `propext`, `Classical.choice` and `Quot.sound`. The replay scripts use private module data to see the bodies of the declarations. They reject either statement module in the proof closure, local axioms and proof holes, and replay the local declarations in the Lean kernel against the imported external dependencies.

[ProofRoutes.lean](ProofRoutes.lean) follows references in proof bodies through the project modules. It fails if a required step is absent or if any named superseded alternative is reached. The list of checks is explicit in the script. This verifies which arguments the named results use. Neither the traversal nor the statement comparison verifies a natural-language paraphrase.

## Reproduce

From a clean checkout or extraction, run the following commands in the directory containing `lakefile.toml`. The optional source check uses Python 3.11 or newer.

```sh
sha256sum --check SHA256SUMS
sha256sum --check paper/SHA256SUMS
python3 check_sources.py
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean GeometryAudit.lean
lake env lean Replay.lean
lake env lean -o .lake/build/lib/lean/Paper.olean Paper.lean
lake env lean paper/ReplayPaper.lean
lake env lean ProofRoutes.lean
```

For the comparisons, put Lean's `leanexport` and `con-ron` executables on the search path. Run

```sh
lake build Challenge LegacyChallenge
lake env python3 verify_extended.py
lake env python3 verify_extended.py --legacy
```

The first Python invocation runs the default and extended comparisons. Use `--primary` or `--extended` to select one. The second invocation independently compares the original 104 targets against Solution. The script exports the targets from each module separately and invokes `con-ron --verified --jobs=4 --compare`. It checks that the reported justified names match the requested names.

The default [configuration](comparator.json) selects two goals. The [historical configuration](legacy-comparator.json) uses the earlier statements now in LegacyChallenge. For the extended comparison a temporary statement module adds `brown_input`, `Circle.lift_all`, `graph_wreath`, `central_action`, `f_index`, `sigma_index`, `comparison_input`, `seven_inputs` and the two unconditional results. All names have prefix `Schesler.`. The default Lake build excludes the statement files. The extended list retains the independent proofs `Circle.lift_all` and `central_action` for compatibility. The main theorems use `Circle.Thompson.lift_via_extension` and `flag_action`, both covered by the axiom audit, kernel replay and dependency check.

## Scope and provenance

- [SolutionCore.lean](SolutionCore.lean) contains the construction and most of the reduction. [Solution.lean](Solution.lean) imports it and supplies the character formulas and concluding reduction. Naming the canonical subgroup instance explicitly in both statements and solution avoids a difference in automatically generated proof names after the split. Its proof is `inferInstance`.
- Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36` and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` were used with a new project build directory. Lake used local overrides for the pinned dependency checkouts and the existing Mathlib cache. The distribution uses canonical Git references. A fresh network download was not tested.
- The seven geometric inputs are closed proofs. The earlier `DiscreteInput` is outside their conjunction and neither final theorem assumes it. See [the mathematical guide](PROOF_GUIDE.md) for the distinct character spaces in the two constructions.
- [Palomar](https://palomar-registry.org/how-to-submit) requires a public repository and an immutable commit. The root contains the project, metadata, licence and comparison configuration. The source check is a local safeguard. The registry has its own protected Comparator run, independent checkers, rendering and review. No registration, registry verdict or independent human review is claimed.
