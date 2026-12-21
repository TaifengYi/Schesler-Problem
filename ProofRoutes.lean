/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public meta import Lean.Elab.Command

/-!
# Check which proofs the public conclusions actually use

Run from the repository root after building Geometry and compiling Paper.
Walk the bodies of the project's constants (including private proofs) in
Lean's imported environment. This complements, but cannot replace, kernel
replay and verification of the formal statements.
-/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← importModules #[{ module := `Paper }] {} (level := .private)
  let files := (← System.FilePath.readDir ".").map (·.fileName)
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if files.contains (m.toString ++ ".lean") then
      for c in d.constants do
        localDecls := localDecls.insert c.name c
  let main := [`Schesler.Circle.extension_unconditional, `Schesler.Circle.full_solution]
  let required := [
    `Schesler.Short.Cubes.from_finite_graphs, `Schesler.Short.finite_cube_fills,
    `Schesler.Short.normal_coset_product, `Schesler.Short.corner_kernel_description,
    `Schesler.Short.graph_wreath_sufficiency, `Schesler.Short.central_action,
    `Schesler.TupleComparison.comparison_maps, `Schesler.TupleComparison.eventually_exact,
    `Schesler.Resolution.clique_generators_of_typeFP, `Schesler.Resolution.graph_homSigma_necessary,
    `Schesler.typeF_of_extension, `Schesler.Circle.Thompson.base_allF,
    `Schesler.Circle.Thompson.lift_via_extension, `Schesler.Circle.Thompson.range_deck,
    `Schesler.Circle.Endpoints.two_turns, `Schesler.Circle.Endpoints.half_cube,
    `Schesler.Circle.Endpoints.quarter_fifth, `Schesler.Circle.Endpoints.right_cube,
    `Schesler.Circle.Endpoints.no_lift_character, `Schesler.Circle.Short.full_character,
    `Schesler.Circle.overG_avoids_short, `Schesler.Circle.pull_necessary_short]
  let legacy := localDecls.toList.filter fun p =>
    p.1.toString.endsWith ".Schesler.Resolution.eventually_exact"
  unless legacy.length == 1 do throwError "Expected one earlier induction, found {legacy.length}"
  let old := (legacy.map Prod.fst) ++ [
    `Schesler.Wall.cube_fills, `Schesler.central_finite_index, `Schesler.central_action,
    `Schesler.Circle.lift_all, `Schesler.Circle.LiftComplex.allF,
    `Schesler.Circle.no_lift_character, `Schesler.Circle.full_character,
    `Schesler.Circle.properties, `Schesler.Circle.pull_necessary, `Schesler.Circle.overG_not_fp,
    `Schesler.Circle.integral_not_fp, `Schesler.Circle.all_degrees_formula,
    `Schesler.Circle.full_reduction, `Schesler.Circle.same_group]
  let cor := [`Schesler.Circle.same_group_short, `Schesler.Circle.slope_drop_short,
    `Schesler.Circle.limit_pull_short]
  for n in required ++ old ++ cor do
    unless localDecls.contains n do throwError "Declaration not loaded: {n}"
  for root in main ++ [`Schesler.Paper.sigma_formula, `Schesler.Paper.preimage_formula,
      `Schesler.Paper.primitive_kernel, `Schesler.Paper.coordinates, `Schesler.Paper.three_answers,
      `Schesler.Paper.clique_formula] do
    let mut pending := #[root]
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let x := pending.back!
      pending := pending.pop
      if seen.contains x then continue
      let some c := localDecls[x]? | continue
      seen := seen.insert x
      if let some v := c.value? true then
        pending := pending ++ v.getUsedConstants
    let expected := if main.contains root then required else
      if root == `Schesler.Paper.coordinates then [`Schesler.Circle.Endpoints.no_lift_character]
      else if root == `Schesler.Paper.clique_formula then
        [`Schesler.Circle.Thompson.lift_via_extension, `Schesler.Short.finite_cube_fills,
         `Schesler.TupleComparison.eventually_exact]
      else [`Schesler.Circle.all_degrees_unconditional]
    let extra := if root == `Schesler.Circle.full_solution || root == `Schesler.Paper.three_answers
      then cor else []
    let missing := (expected ++ extra).filter fun x => !seen.contains x
    let reused := old.filter seen.contains
    unless missing.isEmpty && reused.isEmpty do
      throwError "{root}: missing {missing}, reused {reused}"
    logInfo m!"{root}: found all {(expected ++ extra).length} selected steps, no excluded alternatives."
