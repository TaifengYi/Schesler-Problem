/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaAscent

@[expose] public section


open Metric
namespace Schesler.Prism
noncomputable section

variable {k j : ℕ}

def joinDisk (p : Disk k × Disk j) : Disk (k+j) :=
  ⟨Fin.append p.1.val p.2.val,mem_closedBall_zero_iff.mpr <|
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
      intro i
      cases i using Fin.addCases with
      | left l =>
        rw [Fin.append_left]
        exact (norm_le_pi_norm p.1.val l).trans (mem_closedBall_zero_iff.mp p.1.property)
      | right l =>
        rw [Fin.append_right]
        exact (norm_le_pi_norm p.2.val l).trans (mem_closedBall_zero_iff.mp p.2.property))⟩

def partDisk (x : Disk (k+j)) : Disk k × Disk j :=
  (⟨fun i => x.val (Fin.castAdd j i), mem_closedBall_zero_iff.mpr <|
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        (norm_le_pi_norm x.val (Fin.castAdd j i)).trans (mem_closedBall_zero_iff.mp x.property)⟩,
   ⟨fun i => x.val (Fin.natAdd k i), mem_closedBall_zero_iff.mpr <|
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        (norm_le_pi_norm x.val (Fin.natAdd k i)).trans (mem_closedBall_zero_iff.mp x.property)⟩)

/-- The sup norm identifies a product of two closed cubes with one closed cube. -/
def combine (k j : ℕ) : Disk k × Disk j ≃ₜ Disk (k+j) where
  toFun := joinDisk
  invFun := partDisk
  left_inv p := Prod.ext (Subtype.ext (funext fun i => Fin.append_left p.1.val p.2.val i))
    (Subtype.ext (funext fun i => Fin.append_right p.1.val p.2.val i))
  right_inv x := Subtype.ext (Fin.append_castAdd_natAdd (f := x.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      exact (continuous_apply l).comp (continuous_subtypeVal.comp continuous_fst)
    | right l =>
      simp only [Fin.append_right]
      exact (continuous_apply l).comp (continuous_subtypeVal.comp continuous_snd)
  continuous_invFun := by
    unfold partDisk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (continuous_apply (Fin.castAdd j i)).comp continuous_subtypeVal
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact (continuous_apply (Fin.natAdd k i)).comp continuous_subtypeVal

theorem combine_open (u : Disk k) (v : Disk j) :
    (combine k j (u,v)).val ∈ ball 0 1 ↔ u.val ∈ ball 0 1 ∧ v.val ∈ ball 0 1 := by
  change Fin.append u.val v.val ∈ ball 0 1 ↔ _
  rw [mem_ball_zero_iff,mem_ball_zero_iff,mem_ball_zero_iff,
    pi_norm_lt_iff zero_lt_one,pi_norm_lt_iff zero_lt_one,pi_norm_lt_iff zero_lt_one]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd j i),
      fun i => by simpa only [Fin.append_right] using h (Fin.natAdd k i)⟩
  · rintro ⟨h₁,h₂⟩ i
    cases i using Fin.addCases with
    | left l => rw [Fin.append_left];exact h₁ l
    | right l => rw [Fin.append_right];exact h₂ l

private theorem rim_iff {n : ℕ} (x : Disk n) :
    x.val ∈ sphere 0 1 ↔ x.val ∉ ball 0 1 := by
  rw [mem_sphere_zero_iff_norm,mem_ball_zero_iff,not_lt]
  exact ⟨fun e => e.ge,fun h => le_antisymm (mem_closedBall_zero_iff.mp x.property) h⟩

theorem combine_boundary (u : Disk k) (v : Disk j) :
    (combine k j (u,v)).val ∈ sphere 0 1 ↔ u.val ∈ sphere 0 1 ∨ v.val ∈ sphere 0 1 := by
  rw [rim_iff,rim_iff,rim_iff,combine_open,not_and_or]

end
end Schesler.Prism
