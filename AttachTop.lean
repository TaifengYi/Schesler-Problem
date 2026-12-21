/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaIndex

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler
noncomputable section

/-- Continuous disk maps agreeing on the attaching spheres extend a map on
the lower skeleton over the whole finite-dimensional complex. -/
theorem extend_top {Z W : Type} [TopologicalSpace Z] [T2Space Z] [TopologicalSpace W]
    {cw : CWComplex (univ : Set Z)} {n : ℕ}
    (hd : ∀ k > n, IsEmpty (cw.cell k)) {b : Z → W}
    (cb : ContinuousOn b (skeletonLT (univ : Set Z) (n : ℕ∞)))
    {v : cw.cell n → Prism.Disk n → W} (cv : ∀ j, Continuous (v j))
    (hv : ∀ j, ∀ x : Prism.Rim n, v j (Prism.inc x) = b (cw.map n j x)) :
    ∃ c : Z → W, Continuous c ∧ EqOn c b (skeletonLT (univ : Set Z) (n : ℕ∞)) ∧
      ∀ j, ∀ x : Prism.Disk n, c (cw.map n j x) = v j x := by
  obtain ⟨c,hc,hv'⟩ := paste_skeleton (cw := cw) b v hv
  refine ⟨c,continuousOn_univ.mp ?_,hc,hv'⟩
  rw [← skeletonLT_top_of_dim hd]
  apply continuousOn_skeletonLT (cw := cw)
  intro k hk i
  rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with e|h
  · subst k
    simp_rw [hv' i]
    exact cv _
  · have low (x : Prism.Disk k) : cw.map k i x ∈ skeletonLT (univ : Set Z) (n : ℕ∞) :=
      CWComplex.skeletonLT_mono (show (k : ℕ∞) + 1 ≤ n by exact_mod_cast h)
        (CWComplex.closedCell_subset_skeletonLT (C := (univ : Set Z)) k i ⟨x.val,x.property,rfl⟩)
    simp_rw [fun x => hc (low x)]
    exact cb.comp_continuous (cw.continuousOn k i).domRestrict low

theorem extend_disk_real {k : ℕ} (f : Prism.Rim k → ℝ) (hf : Continuous f) :
    ∃ u : Prism.Disk k → ℝ, Continuous u ∧ ∀ x : Prism.Rim k, u (Prism.inc x) = f x := by
  apply fills_disk (m := k) (by infer_instance) _ le_rfl f hf
  intro j _ g cg _
  refine ⟨0,fun p => (1 - (p.1 : ℝ)) * g p.2,
    (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (cg.comp continuous_snd), ?_, ?_, fun _ => mem_univ _⟩
  · intro x
    simp
  · intro x
    simp

/-- Disjoint open subsets of a sphere extend to disjoint open subsets
of the closed disk by radial projection away from the centre. -/
theorem separate_disk {k : ℕ} (U V : Set (Prism.Rim k)) (hu : IsOpen U) (hv : IsOpen V)
    (hd : Disjoint U V) :
    ∃ U' V' : Set (Prism.Disk k), IsOpen U' ∧ IsOpen V' ∧ Disjoint U' V' ∧
      ∀ x : Prism.Rim k, (Prism.inc x ∈ U' ↔ x ∈ U) ∧ (Prism.inc x ∈ V' ↔ x ∈ V) := by
  let S := {x : Prism.Disk k | 0 < ‖x.val‖}
  have hs : IsOpen S := isOpen_lt continuous_const continuous_subtypeVal.norm
  have hn (x : S) : ‖x.val.val‖ ≠ 0 := (show 0 < ‖x.val.val‖ from x.property).ne'
  let r (x : S) : Prism.Rim k := ⟨‖x.val.val‖⁻¹ • x.val.val, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (hn x)])⟩
  have cv : Continuous (fun x : S => x.val.val) := continuous_subtypeVal.comp continuous_subtypeVal
  have cr : Continuous r := ((cv.norm.inv₀ hn).smul cv).subtype_mk _
  let E (A : Set (Prism.Rim k)) := Subtype.val '' (r ⁻¹' A)
  have ee (A : Set (Prism.Rim k)) (x : Prism.Rim k) : Prism.inc x ∈ E A ↔ x ∈ A := by
    let y : S := ⟨Prism.inc x,show 0 < ‖x.val‖ by rw [mem_sphere_zero_iff_norm.mp x.property];exact zero_lt_one⟩
    have hy : r y = x := Subtype.ext (by
      change ‖x.val‖⁻¹ • x.val = x.val
      rw [mem_sphere_zero_iff_norm.mp x.property,inv_one,one_smul])
    constructor
    · rintro ⟨z,hz,ez⟩
      have : z = y := Subtype.ext ez
      simpa only [mem_preimage,this,hy] using hz
    · exact fun hx => ⟨y,show r y ∈ A by rw [hy];exact hx,rfl⟩
  refine ⟨E U,E V,hs.isOpenMap_subtypeVal _ (hu.preimage cr),
    hs.isOpenMap_subtypeVal _ (hv.preimage cr),?_,fun x => ⟨ee U x,ee V x⟩⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have : y = x := Subtype.ext e
  subst y
  exact Set.disjoint_left.mp hd hx hy

end
end Schesler
