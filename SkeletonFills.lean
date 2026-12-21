/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SphereLower
public import CellMaps

@[expose] public section


open Function Metric Topology Topology.CWComplex Set

namespace Schesler
noncomputable section

/-- A contraction gives compatible unfiltered fillings in every degree. -/
theorem contractible_fills {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y] (m : ℕ) :
    Fills m (univ : Set Y) univ := by
  obtain ⟨y,⟨H⟩⟩ := id_nullhomotopic Y
  intro k _ f cf _
  exact ⟨y,fun a => H (a.1,f a.2),H.continuous.comp
    (continuous_fst.prodMk (cf.comp continuous_snd)),fun x => H.apply_zero _,
    fun x => H.apply_one _,fun _ => mem_univ _⟩

namespace Lowering

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] (cw : CWComplex (univ : Set Y))
    {m k : ℕ}

/-- The dimensions of cells meeting any compact set have a finite upper bound. -/
theorem bounded_dimension {A : Set Y} (ha : IsCompact A) :
    ∃ N : ℕ, A ⊆ skeleton (univ : Set Y) (N : ℕ∞) := by
  obtain ⟨N,hN⟩ := ((compact_cells (cw := cw) ha).image Sigma.fst).bddAbove
  refine ⟨N,?_⟩
  intro y hy
  have h := (Set.ext_iff.mp (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set Y)))
    y).mpr (mem_univ _)
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  obtain ⟨j,hj⟩ := mem_iUnion.mp hn
  have le : n ≤ N := hN ⟨⟨n,j⟩,⟨y,hy,hj⟩,rfl⟩
  exact CWComplex.mem_skeleton_iff.mpr ⟨n,ENat.natCast_le_natCast.mpr le,j,hj⟩

/-- Successively remove higher cells, fixing every point whose image
already lies in the desired skeleton. -/
theorem relative_sphere (hk : k ≤ m) {f : Sph k → Y} (hf : Continuous f) :
    ∃ g : Sph k → Y, Continuous g ∧ (∀ x, g x ∈ skeleton (univ : Set Y) (m : ℕ∞)) ∧
      ∀ x, f x ∈ skeleton (univ : Set Y) (m : ℕ∞) → g x = f x := by
  obtain ⟨N,hs⟩ := bounded_dimension cw (isCompact_range hf)
  induction N generalizing f with
  | zero =>
    exact ⟨f,hf,fun x => CWComplex.skeleton_mono (ENat.natCast_le_natCast.mpr (Nat.zero_le m))
      (hs (mem_range_self x)),fun _ _ => rfl⟩
  | succ N ih =>
    by_cases e : N + 1 ≤ m
    · exact ⟨f,hf,fun x => CWComplex.skeleton_mono (ENat.natCast_le_natCast.mpr e)
        (hs (mem_range_self x)),fun _ _ => rfl⟩
    have h : m ≤ N := Nat.le_of_lt_succ (not_le.mp e)
    obtain ⟨H,cH,_,hH,fixed,_⟩ := lower cw (Nat.lt_succ_of_le (hk.trans h)) hf
      (fun x => hs (mem_range_self x))
    let F (x : Sph k) := H (1,x)
    have cF : Continuous F := cH.comp (continuous_const.prodMk continuous_id)
    have Fmem : range F ⊆ skeleton (univ : Set Y) (N : ℕ∞) := by
      rintro _ ⟨x,rfl⟩
      have he := hH x
      rw [Nat.cast_succ] at he
      exact he
    obtain ⟨g,cg,hg,fg⟩ := ih cF Fmem
    refine ⟨g,cg,hg, fun x hx => ?_⟩
    have ex : F x = f x := fixed 1 x (by
      rw [Nat.cast_succ]
      exact CWComplex.skeleton_mono (ENat.natCast_le_natCast.mpr h) hx)
    exact (fg x (ex.symm ▸ hx)).trans ex

private abbrev CubeDisk (k : ℕ) := ↥(closedBall (0 : Cube k) 1)

/-- The disk is the top face of the sup-norm sphere one dimension higher,
with a retraction by forgetting the first coordinate. -/
private def face (x : CubeDisk k) : Sph k :=
  ⟨Fin.cons (α := fun _ => ℝ) 1 x.val, mem_sphere_zero_iff_norm.mpr (by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero,norm_one]
      | succ j =>
        rw [Fin.cons_succ]
        exact (norm_le_pi_norm x.val j).trans (mem_closedBall_zero_iff.mp x.property)
    · have h := norm_le_pi_norm (Fin.cons (α := fun _ => ℝ) 1 x.val) 0
      rwa [Fin.cons_zero,norm_one] at h)⟩

private def retractFace (x : Sph k) : CubeDisk k :=
  ⟨fun i => x.val i.succ, mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (norm_le_pi_norm x.val i.succ).trans (mem_sphere_zero_iff_norm.mp x.property).le)⟩

private theorem continuous_face : Continuous (@face k) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ j => exact (continuous_apply j).comp continuous_subtypeVal

private theorem continuous_retractFace : Continuous (@retractFace k) :=
  (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtypeVal).subtype_mk _

/-- Relative cellular approximation of disks by projecting onto a face. -/
theorem relative_disk (hk : k ≤ m) {f : ↥(closedBall (0 : Cube k) 1) → Y}
    (hf : Continuous f) :
    ∃ g : ↥(closedBall (0 : Cube k) 1) → Y, Continuous g ∧
      (∀ x, g x ∈ skeleton (univ : Set Y) (m : ℕ∞)) ∧
      ∀ x, f x ∈ skeleton (univ : Set Y) (m : ℕ∞) → g x = f x := by
  obtain ⟨g,cg,hg,fg⟩ := relative_sphere cw hk (hf.comp continuous_retractFace)
  refine ⟨g ∘ face,cg.comp continuous_face,fun x => hg _,fun x hx => ?_⟩
  exact fg (face x) hx

end Lowering

theorem skeleton_fills_of {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (cw : CWComplex (univ : Set Y)) (m : ℕ) (hne : Nonempty Y) (hf : Fills m (univ : Set Y) univ) :
    Fills m (univ : Set ↥(skeleton (univ : Set Y) (m : ℕ∞))) univ := by
  intro k hk f cf _
  obtain ⟨u,cu,eu⟩ := fills_disk (Z := Y) hne hf hk
    (Subtype.val ∘ f) (continuous_subtypeVal.comp cf)
  obtain ⟨g,cg,hg,eg⟩ := Lowering.relative_disk cw hk cu
  let B := ↥(closedBall (0 : Fin (k+1) → ℝ) 1)
  let S := ↥(sphere (0 : Fin (k+1) → ℝ) 1)
  let G : B → ↥(skeleton (univ : Set Y) (m : ℕ∞)) := fun x => ⟨g x,hg x⟩
  let p (a : unitInterval × S) : B := ⟨(1 - (a.1 : ℝ)) • a.2.val, by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr a.1.property.2),
      mem_sphere_zero_iff_norm.mp a.2.property,mul_one]
    exact sub_le_self _ a.1.property.1⟩
  have cp : Continuous p :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  let o : B := ⟨0,mem_closedBall_self zero_le_one⟩
  refine ⟨G o,G ∘ p,(cg.subtype_mk _).comp cp, ?_,?_,fun _ => mem_univ _⟩
  · intro x
    let i : B := ⟨x.val,sphere_subset_closedBall x.property⟩
    have eq : p (0,x) = i := Subtype.ext (by
      change (1 - (0 : ℝ)) • x.val = x.val
      rw [sub_zero,one_smul])
    have h : u i = (f x).val := eu x
    rw [comp_apply,eq]
    exact Subtype.ext <| (eg i (h.symm ▸ (f x).property)).trans h
  · intro x
    apply congrArg G
    exact Subtype.ext (by
      change (1 - (1 : ℝ)) • x.val = 0
      rw [sub_self,zero_smul])

/-- The intrinsic m-skeleton of a contractible CW complex has all
unfiltered sphere fillings through dimension m−1. Extend into the ambient
complex, then lower the disk relative to its boundary. -/
theorem skeleton_fills {Y : Type} [TopologicalSpace Y] [T2Space Y] [ContractibleSpace Y]
    (cw : CWComplex (univ : Set Y)) (m : ℕ) :
    Fills m (univ : Set ↥(skeleton (univ : Set Y) (m : ℕ∞))) univ :=
  skeleton_fills_of cw m inferInstance (contractible_fills m)

end
end Schesler
