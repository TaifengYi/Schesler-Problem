/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module
import all SolutionCore
import all Solution
public import Solution

namespace Schesler
open Function

variable {d : ℕ}

public theorem primitive_weight_pos {v : Vec d} (hv : Primitive v) : 0 < weight v := by
  apply weight_pos
  rintro rfl
  obtain ⟨z,h⟩ := hv
  simp [pair] at h

namespace Circle

public theorem circleOver_fg (D₀ : AddSubgroup (Vec d)) : Group.FG (circleOver D₀) := by
  have hf := lamps_fg
  have hd : IsAddFG D₀ := D₀.fg_toIntSubmodule_iff.mp .of_finite
  have hD : IsMulFG D₀.toSubgroup := D₀.fg_iff_mul_fg.mp hd
  have e : circleOver D₀ = (⊤ : Subgroup Lamps).prod D₀.toSubgroup := by
    ext g
    exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  rw [e]
  infer_instance

/-- The subgroup with trivial holonomy is finitely generated as soon as
the degree-one orbit condition holds over the given translation lattice. -/
public theorem overG_finite_generation (hd : 0 < d) (D₀ : AddSubgroup (Vec d))
    (ha : Avoids D₀ 1) :
    ∃ H : Subgroup (overG D₀), H.subtype.range.index ≠ 0 ∧ Group.FG H := by
  let L := onSubgroup (circleGraph d) (circleOver D₀)
  have ho : OrbitTest L ⊤ 1 :=
    (restrictOrbits _ _ 1).mpr ((circle_threshold hd D₀ 1).mpr ha)
  have hfg := circleOver_fg D₀
  obtain ⟨e⟩ := hol_ker_equiv
  have hk : Group.FG hol.ker := (isMulFG_congr e).mpr (by infer_instance)
  refine ⟨(restrictedHol D₀).ker,restrictedHol_index D₀,?_⟩
  apply (isMulFG_congr (restrictedHolEquiv D₀)).mp
  exact productGroup_fg _ (expanded_orbits L ho)

end Circle
end Schesler
