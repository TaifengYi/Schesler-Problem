# Local verification record

Checked on 21 December 2026. The unit of comparison is the set of 25 declarations in `comparator.json`.

## Results

| Check | Observed result |
| --- | --- |
| Lean | 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Mathlib | v4.37.1, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Source build | Both libraries compiled. A fresh project directory gave the same result and axiom report. |
| Solution | 1,976 lines. No proof holes, custom axioms or native decision procedures. |
| Challenge | 583 lines, 25,824 bytes. Exactly 25 deliberate statement holes. |
| Axiom audit | Each listed declaration depends on `propext`, `Classical.choice` and `Quot.sound` only. |
| Comparator | The supplied targets matched and the default Lean kernel accepted the Solution from the local exports. |
| con-ron | Verified comparison accepted 19,225 Solution declarations and 15,103 Challenge declarations in the exported closures. All 25 Challenge targets were justified by the Solution. |

The Challenge exceeds Palomar’s 300-line advisory threshold. It includes the explicit group presentations, actions, CW definitions and assumptions for auditability. It is below the published hard limits of 1,000 lines and 100 KiB.

## How these checks were run

The project was built by Lake against local copies of the pinned dependencies. Local package overrides selected the dependency source trees and Mathlib cache. The Mathlib release archive records the same commit as the manifest. The archive supplied here contains only canonical Git dependencies. A fresh network checkout by the registry was not tested.

The toolchain’s `leanexport` exported the selected declarations, the permitted axioms and the built-in constants used by Lake. Comparator first compared the statements and checked their axioms. The local sandbox could not initialize its loopback interface. For the local data-only comparison, Comparator was run on those two precomputed exports with its sandbox disabled. Its warning and result are reproduced below. con-ron separately read the two exports with `--verified --compare`. These checks do not certify a sandboxed build, registry review, rendering, or registration. For a normal verification environment, use the standard sandboxed `lake comparator` procedure from a fresh checkout.

The result of the comparison is an implication wherever the Challenge includes hypotheses. In particular the code does not construct proofs of `OrderInput` or `GraphWreathInput`. No claim about the validity of the full informal paper follows from the kernel output alone.

## Comparator output

```text
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Independent checker output

The local path in the first line is shortened to a filename.

```text
con-ron: accepted 15103 declarations, 25 axioms justified by the solution Solution.ndjson (19225 declarations accepted) (--verified)
con-ron: theorem Schesler.gauge_criterion justified by the solution
con-ron: theorem Schesler.stabilizer_projection justified by the solution
con-ron: theorem Schesler.orbit_threshold justified by the solution
con-ron: theorem Schesler.primitive_threshold justified by the solution
con-ron: theorem Schesler.concrete_all_levels justified by the solution
con-ron: theorem Schesler.visible_iff justified by the solution
con-ron: theorem Schesler.visible_forever justified by the solution
con-ron: theorem Schesler.graph_threshold justified by the solution
con-ron: theorem Schesler.epimorphism_and_orbits justified by the solution
con-ron: theorem Schesler.rational_action justified by the solution
con-ron: theorem Schesler.stabilizer_rays justified by the solution
con-ron: theorem Schesler.chart_formula justified by the solution
con-ron: theorem Schesler.chart_strict justified by the solution
con-ron: theorem Schesler.chart_limit justified by the solution
con-ron: theorem Schesler.finite_cover justified by the solution
con-ron: theorem Schesler.proper_of_single justified by the solution
con-ron: theorem Schesler.kernel_threshold justified by the solution
con-ron: theorem Schesler.ambient_all justified by the solution
con-ron: theorem Schesler.reduction justified by the solution
con-ron: theorem Schesler.proper_reduction justified by the solution
con-ron: theorem Schesler.marked_all justified by the solution
con-ron: theorem Schesler.restricted_criterion justified by the solution
con-ron: theorem Schesler.artin_criterion justified by the solution
con-ron: theorem Schesler.lattice_threshold justified by the solution
con-ron: theorem Schesler.schesler_reduction justified by the solution
```

## Axiom audit

To regenerate this output after the build, run `lake env lean Audit.lean`.

```text
'Schesler.gauge_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.stabilizer_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.orbit_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.primitive_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.concrete_all_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.visible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.visible_forever' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.graph_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.epimorphism_and_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.rational_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.stabilizer_rays' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.chart_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.chart_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.chart_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.proper_of_single' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.kernel_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.ambient_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.proper_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.marked_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.restricted_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.artin_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.lattice_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.schesler_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
```
