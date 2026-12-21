/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import ControlledHomotopy
public import BrownDelete

@[expose] public section


open Function Metric Topology Topology.CWComplex Set
namespace Schesler.FlagSpace
noncomputable section
attribute [local instance] complex

variable {V Y : Type} [LinearOrder V] {R : V → V → Prop} [TopologicalSpace Y] {m : ℕ}

/-- The skeleton formed by cells of dimension strictly less than m, including
the empty skeleton for m = 0. -/
theorem skeletonLT_support (R : V → V → Prop) (m : ℕ) :
    (skeletonLT (univ : Set (Realization R)) (m : ℕ∞) : Set (Realization R)) =
      {x | (supp x).card ≤ m} := by
  ext y
  constructor
  · intro hy
    obtain ⟨n,hn,s,z,hz,e⟩ := CWComplex.mem_skeletonLT_iff.mp hy
    change disk (R := R) (n := n) s z = y at e
    change (supp y).card ≤ m
    rw [← e,supp_disk _ (mem_ball_zero_iff.mp hz),card_face]
    exact ENat.natCast_lt_natCast.mp hn
  · intro h
    obtain ⟨n,s,z,hz,he⟩ := every_open_cell y
    change (supp y).card ≤ m at h
    rw [← he,supp_disk s hz,card_face] at h
    exact CWComplex.mem_skeletonLT_iff.mpr
      ⟨n,ENat.natCast_lt_natCast.mpr h,s,z,mem_ball_zero_iff.mpr hz,he⟩

/-- The controlled contraction on a flag complex, restricted on the induced
subcomplex on the vertices satisfying P. -/
theorem controlled_homotopy {f : Realization R → Y} {h : Y → ℝ} (P : V → Prop)
    {t : ℝ} (cf : ContinuousOn f {x | (supp x).card ≤ m})
    (ha : ∀ x, (supp x).card ≤ m → (∀ v ∈ supp x, P v) → t ≤ h (f x))
    (y : Y) (hy : t ≤ h y) (hf : Fills m (Set.univ : Set Y) Set.univ)
    (hs : ∀ t, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y}) :
    ∃ (u : ℝ) (H : unitInterval × Realization R → Y), u ≤ t ∧
      ContinuousOn H (Set.univ ×ˢ {x | (supp x).card ≤ m}) ∧
      (∀ x, (supp x).card ≤ m → H (0,x) = f x ∧ H (1,x) = y) ∧
      ∀ a x, (supp x).card ≤ m → (∀ v ∈ supp x, P v) → u ≤ h (H (a,x)) := by
  let A := {x : Realization R | (supp x).card ≤ m ∧ ∀ v ∈ supp x, P v}
  have ca (n) (hn : n < m) (i : FlagCell R n) :
      ((openCell (C := (Set.univ : Set (Realization R))) n i) ∩ A).Nonempty →
      closedCell (C := (Set.univ : Set (Realization R))) n i ⊆ A := by
    rintro ⟨x,⟨w,hw,he⟩,hx⟩ z ⟨b,hb,hb'⟩
    change disk i w = x at he
    change disk i b = z at hb'
    have sub : supp z ⊆ supp x := by
      rw [← he,← hb',supp_disk i (mem_ball_zero_iff.mp hw)]
      exact supp_disk_sub i (mem_closedBall_zero_iff.mp hb)
    exact ⟨(Finset.card_le_card sub).trans hx.1,fun v hv => hx.2 v (sub hv)⟩
  rw [← skeletonLT_support R m] at cf
  have H := Schesler.controlled_homotopy (complex R) cf ca
    (fun x hx => ha x hx.1 hx.2) y hy hf hs
  rw [skeletonLT_support] at H
  obtain ⟨u,H,hu,cH,eH,hH⟩ := H
  exact ⟨u,H,hu,cH,eH,fun a x hx hp => hH a x ⟨hx,hp⟩ hx⟩

end
end Schesler.FlagSpace
