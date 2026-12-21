/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
Run from the project root after building Geometry.
-/
import Geometry
import Lean.Replay
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := (← System.FilePath.readDir ".").map (·.fileName)
  let loc (m : Name) := names.contains (m.toString ++ ".lean")
  let mut math : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut count : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if loc m then
      if m == `Challenge then throwError "Unexpected Challenge import"
      count := count + 1
      for i in d.imports do
        unless loc i.module || math.any (·.module == i.module) do
          math := math.push {module := i.module}
      for c in d.constants do
        if c.isAxiom || c.type.hasSorry || (c.value? true).any Expr.hasSorry then
          throwError "Unexpected axiom or hole at {c.name}"
        cs := cs.insert c.name c
  unless cs.contains `Schesler.Circle.full_solution && cs.contains `Schesler.Circle.full_reduction do
    throwError "Run from the project root"
  let base ← importModules math {}
  discard <| base.toKernelEnv.replay cs
  logInfo m!"Kernel replay passed on {count} project modules and {cs.size} unique declaration names."
