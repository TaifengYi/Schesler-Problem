/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownSupport
public import SigmaAscent

@[expose] public section

open Function Metric Topology Set
namespace Schesler.FlagSpace
noncomputable section
variable {V : Type} [LinearOrder V] {R : V → V → Prop}
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem vertex_support (x : V) (hx : R x x) {y} (hy : y ∈ supp (vertex x hx)) : y = x := by
  by_contra h
  have h' := (mem_supp _ _).mp hy
  apply h'
  rw [coeff,vertex_apply,ite_eq_right (Ne.symm h)]

/-- Interpolation in a common simplex, allowing the simplex to vary
over the compact parameter space. -/
theorem blend {f g : X → Realization R} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ t, ∀ u ∈ supp (f t) ∪ supp (g t), ∀ v ∈ supp (f t) ∪ supp (g t), R u v) :
    ∃ H : unitInterval × X → Realization R, Continuous H ∧
      (∀ t, H (0,t) = f t) ∧ (∀ t, H (1,t) = g t) ∧
      ∀ p, supp (H p) ⊆ supp (f p.2) ∪ supp (g p.2) := by
  obtain ⟨A,hA⟩ := compact_support (isCompact_range cf)
  obtain ⟨B,hB⟩ := compact_support (isCompact_range cg)
  let C := A ∪ B
  have sub1 (t) : supp (f t) ⊆ C := Finset.Subset.trans (hA _ (mem_range_self t))
    Finset.subset_union_left
  have sub2 (t) : supp (g t) ⊆ C := Finset.Subset.trans (hB _ (mem_range_self t))
    Finset.subset_union_right
  have zero (y : Realization R) (v) (hv : v ∉ supp y) : coeff y v = 0 :=
    not_ne_iff.mp (mt (mem_supp _ _).mpr hv)
  have sm (y : Realization R) (hy : supp y ⊆ C) : ∑ i : C, coeff y i.val = 1 := by
    rw [Finset.sum_coe_sort,← Finset.sum_subset hy (fun i _ hi => zero y i hi),sum_supp]
  let w (p : unitInterval × X) (i : V) :=
    (1-p.1.val)*coeff (f p.2) i + p.1.val*coeff (g p.2) i
  have nz (p i) (hi : w p i ≠ 0) : i ∈ supp (f p.2) ∪ supp (g p.2) := by
    by_contra e
    rw [Finset.mem_union,not_or] at e
    exact hi (by simp [w,zero _ _ e.1,zero _ _ e.2])
  let u (p : unitInterval × X) : Weights R (fun i : C => i.val) :=
    ⟨fun i => w p i.val,fun i =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.property.2) (coeff_nonneg _ _))
        (mul_nonneg p.1.property.1 (coeff_nonneg _ _)),by
      simp only [w,Finset.sum_add_distrib,← Finset.mul_sum,sm _ (sub1 _),sm _ (sub2 _)]
      ring,fun i j hi hj => h p.2 _ (nz p _ hi) _ (nz p _ hj)⟩
  have cu : Continuous u := continuous_param (fun i =>
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      ((coeff_continuous i.val).comp (cf.comp continuous_snd))).add
      ((continuous_subtypeVal.comp continuous_fst).mul
        ((coeff_continuous i.val).comp (cg.comp continuous_snd))))
  have ev (y : Realization R) (hy : supp y ⊆ C) (p : V → ℝ) :
      ∑ i : C, coeff y i.val * p i.val = y.eval p := by
    rw [Finset.sum_coe_sort C (fun i => coeff y i * p i)]
    exact (Finset.sum_subset hy (fun i _ hi => by rw [zero _ _ hi,zero_mul])).symm.trans
      (eval_supp _ _)
  refine ⟨_,continuous_chart.comp cu,?_,?_,?_⟩
  · intro t
    exact ext fun p => by change (∑ i : C, w (0,t) i.val * p i.val) = _; simpa [w] using (ev _ (sub1 t) p)
  · intro t
    exact ext fun p => by change (∑ i : C, w (1,t) i.val * p i.val) = _; simpa [w] using (ev _ (sub2 t) p)
  · intro p i hi
    have hi' := (mem_supp _ _).mp hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (supp_chart (u p) hi)
    rw [Function.comp_apply,coeff_at _ Subtype.val_injective] at hi'
    exact nz p _ hi'

theorem star_disk {n : ℕ} (x : V) (hx : R x x) {f : Prism.Rim n → Realization R}
    (cf : Continuous f) (h : ∀ t, ∀ y ∈ supp (f t), R y x ∧ R x y) :
    ∃ u : Prism.Disk n → Realization R, Continuous u ∧
      (∀ t, u (Prism.inc t) = f t) ∧ ∀ t, ∀ y ∈ supp (u t), R y x ∧ R x y := by
  let Z := {y : Realization R // ∀ v ∈ supp y, R v x ∧ R x v}
  let c : Z := ⟨vertex x hx,fun v hv => by rw [vertex_support _ _ hv];exact ⟨hx,hx⟩⟩
  have hf : Fills n (univ : Set Z) univ := by
    intro k hk g cg _
    have hg : Continuous (fun t => (g t).val) := continuous_subtypeVal.comp cg
    have ha (t) (v) (hv : v ∈ supp (g t).val ∪ supp c.val) :
        v ∈ supp (g t).val ∨ v = x := (Finset.mem_union.mp hv).imp_right (vertex_support x hx)
    obtain ⟨H,cH,h0,h1,hs⟩ := blend hg (continuous_const (y := c.val)) (by
      intro t u hu v hv
      rcases ha t u hu with hu|rfl <;> rcases ha t v hv with hv|rfl
      · exact coeff_pair _ ((mem_supp _ _).mp hu) ((mem_supp _ _).mp hv)
      · exact ((g t).property _ hu).1
      · exact ((g t).property _ hv).2
      · exact hx)
    have hm (p) (v) (hv : v ∈ supp (H p)) : R v x ∧ R x v := by
      rcases ha p.2 v (hs p hv) with hv|rfl
      · exact (g p.2).property v hv
      · exact ⟨hx,hx⟩
    exact ⟨c,fun p => ⟨H p,hm p⟩,cH.subtype_mk _,fun t => Subtype.ext (h0 t),
      fun t => Subtype.ext (h1 t),fun _ => mem_univ _⟩
  obtain ⟨u,cu,hu⟩ := fills_disk ⟨c⟩ hf le_rfl (fun t => ⟨f t,h t⟩) (cf.subtype_mk _)
  exact ⟨fun t => (u t).val,continuous_subtypeVal.comp cu,fun t => congrArg Subtype.val (hu t),
    fun t => (u t).property⟩

end
end Schesler.FlagSpace
