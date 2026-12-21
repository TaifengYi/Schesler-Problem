/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownMatching
public import BrownLinks
public import BrownProduct
public import Compression
public import ActionAssemble
public import DegreeOne

@[expose] public section


namespace Schesler
open DyadicAction Forest.Stein

/-- Brown finiteness of Thompson's group and all its nonempty finite powers. -/
theorem brown_input : BrownInput :=
  brown_of_one (brown_from_links (links_from_matchings (fun {_ _} h => matching_fills h)))

/-- A free model is built by attaching finitely many orbits of disks at
each stage. The stabilizer models need only be finite in the indicated degrees. -/
theorem cw_action_criterion : CWActionCriterion :=
  criterion_of_compression Compress.compression

theorem Circle.lift_all : AllF Circle.T :=
  Circle.LiftComplex.allF cw_action_criterion brown_input

theorem four_inputs : BrownInput ∧ AllF Circle.T ∧ Circle.FIndexInput ∧ Circle.SigmaIndexInput :=
  ⟨brown_input, Circle.lift_all, f_index, sigma_index⟩

end Schesler
