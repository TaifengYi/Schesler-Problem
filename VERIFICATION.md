# Local verification record

Checked on 21 December 2026. The 104 comparison targets are identified by the enclosed `comparator.json`. The moving-cut reduction has seven explicit hypotheses. The earlier fixed-cut reduction has four. A successful axiom audit checks the implication and does not supply its hypotheses.

| Check | Result |
| --- | --- |
| Lean | 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Mathlib | v4.37.1, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Lake | Both modules compiled twice. An empty project build directory yielded the same axiom report. |
| Solution | 10,579 lines. No holes, extra axioms, native decision procedures or build warnings. |
| Challenge | 956 lines, 51,011 bytes, 104 intentional statement holes. |
| Axiom audit | All 104 targets use only `propext`, `Classical.choice` and `Quot.sound`. |
| Comparison | Lean’s default kernel and con-ron in verified mode accepted the comparison on the exported declarations. |

The Challenge exceeds Palomar’s advisory size thresholds. It falls below the hard limits of 1,000 lines and 100 KiB. The definitions expose the actual groups, actions, cochains, CW conditions, monoid resolutions and hypotheses for review.

## Scope of these checks

Lake used local package overrides for the pinned dependency sources and the Mathlib cache. The supplied manifest contains canonical Git references. A network checkout by the registry has not been tested. The toolchain’s `leanexport` exported the target list, permitted axioms and standard primitive declarations for both modules. The comparison used the resulting exports. The local sandbox could not initialize its loopback interface, so the comparison ran with the sandbox disabled. Its warning is preserved below. The second checker independently read the two exports with `--verified --compare`. Neither run constitutes registry verification, human review or publication. A standard sandboxed run in a fresh checkout remains appropriate before submission.

## Compared files

- Solution.lean SHA-256 `7ed27f5ab322957cb2c5bccfc8d1d2016455cb712535070017b052e1ae754118`
- Challenge.lean SHA-256 `335d4c5a3be829e75d62f14b9410a510f80e6371eb3558f6b22285d751841d42`

## Comparator

```text
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Independent comparison

Only the local absolute path has been shortened.

```text
con-ron: accepted 18567 declarations, 104 axioms justified by the solution Solution.ndjson (28917 declarations accepted) (--verified)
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
con-ron: theorem Schesler.DyadicAction.segment justified by the solution
con-ron: theorem Schesler.DyadicAction.interpolate justified by the solution
con-ron: theorem Schesler.DyadicAction.oligo justified by the solution
con-ron: theorem Schesler.DyadicAction.infinite_points justified by the solution
con-ron: theorem Schesler.DyadicAction.stabilizer_exists justified by the solution
con-ron: theorem Schesler.DyadicAction.pointwise_all justified by the solution
con-ron: theorem Schesler.DyadicAction.order_input justified by the solution
con-ron: theorem Schesler.DyadicAction.concrete_orbits justified by the solution
con-ron: theorem Schesler.DyadicAction.concrete_reduction justified by the solution
con-ron: theorem Schesler.sigma_precomp justified by the solution
con-ron: theorem Schesler.sigma_scale justified by the solution
con-ron: theorem Schesler.central_witnesses justified by the solution
con-ron: theorem Schesler.real_lift_character justified by the solution
con-ron: theorem Schesler.proper_in_ambient justified by the solution
con-ron: theorem Schesler.continuous_sigmaPath justified by the solution
con-ron: theorem Schesler.sigma_nonvanishing justified by the solution
con-ron: theorem Schesler.sigma_formula justified by the solution
con-ron: theorem Schesler.sigma_chart justified by the solution
con-ron: theorem Schesler.sigma_chart_limit justified by the solution
con-ron: theorem Schesler.three_properties justified by the solution
con-ron: theorem Schesler.schesler_three justified by the solution
con-ron: theorem Schesler.Bar.orbit_classes justified by the solution
con-ron: theorem Schesler.Bar.lattice_classes justified by the solution
con-ron: theorem Schesler.Bar.kernel_classes justified by the solution
con-ron: theorem Schesler.Bar.all_degrees justified by the solution
con-ron: theorem Schesler.Resolution.not_fp_of_classes justified by the solution
con-ron: theorem Schesler.Resolution.kernel_not_fp justified by the solution
con-ron: theorem Schesler.Resolution.all_degrees_not_fp justified by the solution
con-ron: theorem Schesler.Resolution.graph_not_fp justified by the solution
con-ron: theorem Schesler.Resolution.positive_not_fp justified by the solution
con-ron: theorem Schesler.Resolution.typeFP_of_le justified by the solution
con-ron: theorem Schesler.Resolution.positive_not_fp_of_le justified by the solution
con-ron: theorem Schesler.Resolution.hom_sigma_necessary justified by the solution
con-ron: theorem Schesler.Resolution.hom_sigma_stabilizers justified by the solution
con-ron: theorem Schesler.Resolution.dyadic_omission justified by the solution
con-ron: theorem Schesler.Resolution.transport_classes justified by the solution
con-ron: theorem Schesler.Resolution.proper_obstructions justified by the solution
con-ron: theorem Schesler.raag_torsion_free justified by the solution
con-ron: theorem Schesler.dyadic_torsion_free justified by the solution
con-ron: theorem Schesler.DyadicAction.two_generators justified by the solution
con-ron: theorem Schesler.DyadicAction.fg justified by the solution
con-ron: theorem Schesler.ambient_fg justified by the solution
con-ron: theorem Schesler.kernel_fg justified by the solution
con-ron: theorem Schesler.Resolution.fp_one_of_cayley justified by the solution
con-ron: theorem Schesler.Resolution.fp_one_of_fg justified by the solution
con-ron: theorem Schesler.Resolution.cayley_of_fp_one justified by the solution
con-ron: theorem Schesler.Resolution.fg_of_fp_one justified by the solution
con-ron: theorem Schesler.Resolution.sigma_one_graph justified by the solution
con-ron: theorem Schesler.Resolution.sigma_one_formula justified by the solution
con-ron: theorem Schesler.Resolution.dyadic_kernel_fg justified by the solution
con-ron: theorem Schesler.Resolution.dyadic_sigma_one justified by the solution
con-ron: theorem Schesler.Resolution.sharp_second_degree justified by the solution
con-ron: theorem Schesler.Resolution.fp_zero justified by the solution
con-ron: theorem Schesler.Resolution.first_two_drops justified by the solution
con-ron: theorem Schesler.Resolution.first_two_lengths justified by the solution
con-ron: theorem Schesler.Resolution.fg_ker_iff_fp_one justified by the solution
con-ron: theorem Schesler.Resolution.discrete_hom_sigma_one justified by the solution
con-ron: theorem Schesler.translation_split justified by the solution
con-ron: theorem Schesler.extra_character justified by the solution
con-ron: theorem Schesler.Circle.T_generators justified by the solution
con-ron: theorem Schesler.Circle.T_fg justified by the solution
con-ron: theorem Schesler.Circle.no_lift_character justified by the solution
con-ron: theorem Schesler.Circle.typeFP_equiv justified by the solution
con-ron: theorem Schesler.Circle.proper_family_transfer justified by the solution
con-ron: theorem Schesler.Circle.rational_dense justified by the solution
con-ron: theorem Schesler.Circle.irrational_dense justified by the solution
con-ron: theorem Schesler.Circle.irrational_gdelta justified by the solution
con-ron: theorem Schesler.Circle.irrational_interior_empty justified by the solution
con-ron: theorem Schesler.Circle.irrational_not_open justified by the solution
con-ron: theorem Schesler.Circle.verified_extension justified by the solution
con-ron: theorem Schesler.Circle.betti_realization justified by the solution
con-ron: theorem Schesler.Circle.intersection_thin justified by the solution
con-ron: theorem Schesler.Circle.verified_rank_two justified by the solution
con-ron: theorem Schesler.Circle.extension_formula justified by the solution
con-ron: theorem Schesler.Circle.full_reduction justified by the solution
con-ron: theorem Schesler.Circle.countable_missed justified by the solution
con-ron: theorem Schesler.Circle.limit_measure justified by the solution
con-ron: theorem Schesler.Circle.ray_density justified by the solution
con-ron: theorem Schesler.Circle.all_strict justified by the solution
```

## Axiom audit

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
'Schesler.DyadicAction.segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.oligo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.infinite_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.stabilizer_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.pointwise_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.order_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.concrete_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.concrete_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.sigma_precomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.sigma_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.central_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.real_lift_character' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.proper_in_ambient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.continuous_sigmaPath' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.sigma_nonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.sigma_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.sigma_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.sigma_chart_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.three_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.schesler_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Bar.orbit_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Bar.lattice_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Bar.kernel_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Bar.all_degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.not_fp_of_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.kernel_not_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.all_degrees_not_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.graph_not_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.positive_not_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.typeFP_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.positive_not_fp_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.hom_sigma_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.hom_sigma_stabilizers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.dyadic_omission' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.transport_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.proper_obstructions' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.raag_torsion_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.dyadic_torsion_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.two_generators' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.DyadicAction.fg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.ambient_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.kernel_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.fp_one_of_cayley' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.fp_one_of_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.cayley_of_fp_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.fg_of_fp_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.sigma_one_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.sigma_one_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.dyadic_kernel_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.dyadic_sigma_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.sharp_second_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.fp_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.first_two_drops' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.first_two_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.fg_ker_iff_fp_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Resolution.discrete_hom_sigma_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.translation_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.extra_character' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.T_generators' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.T_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.no_lift_character' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.typeFP_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.proper_family_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.rational_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.irrational_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.irrational_gdelta' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.irrational_interior_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.irrational_not_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.verified_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.betti_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.intersection_thin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.verified_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.extension_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.full_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.countable_missed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.limit_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.ray_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.all_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
```
