/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaAscent

@[expose] public section


open Topology Metric Set Function Topology.CWComplex

namespace Schesler
noncomputable section

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
  (cw : CWComplex (Set.univ : Set Y))

/-- A continuous map out of an arbitrary CW complex can be constructed
one skeleton at a time, provided the disk extensions respect the chosen
pointwise condition. There is no local finiteness assumption. -/
theorem cw_section (hz : Nonempty Z) (P : Y → Z → Prop)
    (he : ∀ n (i : cw.cell n) (f : Prism.Rim n → Z),
      Continuous f → (∀ x : Prism.Rim n, P (cw.map n i x) (f x)) →
      ∃ u : Prism.Disk n → Z, Continuous u ∧ (∀ x, u (Prism.inc x) = f x) ∧
        ∀ x : Prism.Disk n, P (cw.map n i x) (u x)) :
    ∃ f : Y → Z, Continuous f ∧ ∀ y, P y (f y) := by
  let A (n : ℕ) := (skeletonLT (Set.univ : Set Y) (n : ℕ∞) : Set Y)
  have am {k n : ℕ} (h : k ≤ n) : A k ⊆ A n :=
    CWComplex.skeletonLT_mono (ENat.natCast_le_natCast.mpr h)
  have low {k n : ℕ} (hk : k < n) (i : cw.cell k) (x : Prism.Disk k) :
      cw.map k i x ∈ A n :=
    CWComplex.skeletonLT_mono (show (k : ℕ∞) + 1 ≤ n by exact_mod_cast hk)
      (CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set Y)) k i ⟨x.val,x.property,rfl⟩)
  let Stage (n : ℕ) := {f : Y → Z // ContinuousOn f (A n) ∧ ∀ y ∈ A n, P y (f y)}
  have extend (n : ℕ) (f : Stage n) : ∃ u : Stage (n+1), EqOn u.val f.val (A n) := by
    have fr (i : cw.cell n) (x : Prism.Rim n) : cw.map n i x ∈ A n :=
      CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set Y)) n i ⟨x.val,x.property,rfl⟩
    have ex (i : cw.cell n) := he n i (fun x => f.val (cw.map n i x))
      (f.property.1.comp_continuous ((cw.continuousOn n i).comp_continuous continuous_subtypeVal
        (fun x : Prism.Rim n => sphere_subset_closedBall x.property)) (fr i))
      (fun x => f.property.2 _ (fr i x))
    choose v cv ev pv using ex
    obtain ⟨u,hu,hv⟩ := paste_skeleton (cw := cw) f.val v ev
    refine ⟨⟨u,continuousOn_skeletonLT (cw := cw) ?_,?_⟩,hu⟩
    · intro k hk i
      rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with e | hkn
      · subst k
        simp_rw [hv i]
        exact cv _
      · have eq (x : Prism.Disk k) := hu (low hkn i x)
        simp_rw [eq]
        exact f.property.1.comp_continuous (cw.continuousOn k i).domRestrict (low hkn i)
    · intro y hy
      obtain ⟨k,hk,i,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
      let b : Prism.Disk k := ⟨x,ball_subset_closedBall hx⟩
      change P (cw.map k i b) (u (cw.map k i b))
      rcases (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hk)).eq_or_lt with e | hkn
      · subst k
        rw [hv i b]
        exact pv i b
      · rw [hu (low hkn i b)]
        exact f.property.2 _ (low hkn i b)
  let initial : Stage 0 := ⟨fun _ => Classical.choice hz, continuousOn_const,by
    intro y hy
    obtain ⟨n,hn,_⟩ := CWComplex.mem_skeletonLT_iff.mp hy
    exact (Nat.not_lt_zero _ (ENat.natCast_lt_natCast.mp hn)).elim⟩
  choose step hstep using extend
  let F : (n : ℕ) → Stage n := Nat.rec (motive:=Stage) initial step
  have coh {k n : ℕ} (h : k ≤ n) : EqOn (F n).val (F k).val (A k) := by
    induction h with
    | refl => exact fun _ _ => rfl
    | step h ih => exact fun _ hy => (hstep _ (F _) (am h hy)).trans (ih hy)
  have covers (y : Y) : ∃ n, y ∈ A n := by
    have hy : y ∈ ⋃ k, ⋃ i : cell (Set.univ : Set Y) k, openCell (C := (Set.univ : Set Y)) k i := by
      rw [CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set Y))]
      exact mem_univ _
    obtain ⟨k,i,hi⟩ := mem_iUnion₂.mp hy
    exact ⟨k+1,CWComplex.mem_skeletonLT_iff.mpr
      ⟨k,ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k),i,hi⟩⟩
  choose d hd using covers
  let f (y : Y) := (F (d y)).val y
  have glue (k : ℕ) : EqOn f (F k).val (A k) := by
    intro y hy
    rcases le_total k (d y) with h|h
    · exact coh h hy
    · exact (coh h (hd y)).symm
  refine ⟨f,continuous_iff_isClosed.mpr ?_,fun y => (F _).property.2 _ (hd y)⟩
  intro t ht
  apply (CWComplex.closed (Set.univ : Set Y) _ (subset_univ _)).mpr
  intro k i
  let b : Prism.Disk k → Y := fun x => cw.map k i x
  have cb : Continuous b := (cw.continuousOn k i).domRestrict
  have rb : range b = closedCell (C := (Set.univ : Set Y)) k i := by
    ext y
    exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
  have cf : Continuous (f ∘ b) :=
    ((F (k+1)).property.1.comp_continuous cb (low (Nat.lt_succ_self k) i)).congr
      fun x => (glue _ (low (Nat.lt_succ_self k) i x)).symm
  rw [← rb, ← image_preimage_eq_inter_range]
  exact cb.isClosedMap _ (ht.preimage cf)
include cw

/-- Weak contractibility suffices for homotopy uniqueness of maps
*from* a CW complex, even when the target is not a CW complex. -/
theorem cw_homotopic_of_fills (hz : Nonempty Z)
    (hf : ∀ n, Fills n (Set.univ : Set Z) Set.univ) (a b : C(Y,Z)) :
    a.Homotopic b := by
  let P (y : Y) (p : C(unitInterval,Z)) := p 0 = a y ∧ p 1 = b y
  have h := cw_section cw ⟨ContinuousMap.const _ (Classical.choice hz)⟩ P
    (fun n i f cf e => by
      let d : Prism.Disk n → Y := fun x => cw.map n i x
      have cd : Continuous d := (cw.continuousOn n i).domRestrict
      exact Prism.paths hz (hf (n+1)) (Nat.lt_succ_self n) (a ∘ d) (b ∘ d)
        (a.continuous.comp cd) (b.continuous.comp cd) f cf e)
  obtain ⟨p,cp,hp⟩ := h
  exact ⟨⟨⟨fun t => p t.2 t.1,(cp.comp continuous_snd).eval continuous_fst⟩,
    fun y => (hp y).1,fun y => (hp y).2⟩⟩

theorem contractible_of_fills (hne : Nonempty Y)
    (hf : ∀ n, Fills n (Set.univ : Set Y) Set.univ) : ContractibleSpace Y :=
  (contractible_iff_id_nullhomotopic Y).mpr
    ⟨Classical.choice hne,cw_homotopic_of_fills cw hne hf _ _⟩

end
end Schesler
