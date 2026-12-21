/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

open Function Topology Metric Set
namespace Schesler
noncomputable section

variable {Y E G : Type} [TopologicalSpace Y] [TopologicalSpace E]

namespace LiftCells

/-- Contract a closed disk radially, then lift the contraction starting
with a constant lift of its centre. No assumptions on the base space
beyond the covering are needed here. -/
private theorem lift_disk (p : E → Y) (hp : Surjective p) (hc : IsCoveringMap p)
    {n : ℕ} (f : (Fin n → ℝ) → Y) (hf : ContinuousOn f (closedBall 0 1)) :
    ∃ l : (Fin n → ℝ) → E, ContinuousOn l (closedBall 0 1) ∧
      ∀ x ∈ closedBall 0 1, p (l x) = f x := by
  let D := closedBall (0 : Fin n → ℝ) 1
  let b : unitInterval × D → (Fin n → ℝ) := fun z => z.1.val • z.2.val
  have hb (z : unitInterval × D) : b z ∈ D := by
    apply mem_closedBall_zero_iff.mpr
    change ‖z.1.val • z.2.val‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans
      (mem_closedBall_zero_iff.mp z.2.property)
  let H : C(unitInterval × D, Y) :=
    ⟨f ∘ b,hf.comp_continuous (by unfold b; fun_prop) hb⟩
  obtain ⟨e,he⟩ := hp (f 0)
  let f₀ := ContinuousMap.const D e
  have h₀ (a : D) : H (0,a) = p (f₀ a) := by
    change f ((0 : ℝ) • a.val) = p e
    rw [zero_smul,he]
  let L : D → E := fun x => hc.liftHomotopy H f₀ h₀ (1,x)
  let l : (Fin n → ℝ) → E := extend Subtype.val L (fun _ => e)
  have el (x : D) : l x.val = L x := Subtype.val_injective.extend_apply _ _ x
  refine ⟨l,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have eq : D.domRestrict l = L := funext el
    rw [eq]
    exact (hc.liftHomotopy H f₀ h₀).continuous.comp (continuous_const.prodMk continuous_id)
  · intro x hx
    let a : D := ⟨x,hx⟩
    rw [el a]
    have h := congrFun (hc.liftHomotopy_lifts H f₀ h₀) (1,a)
    change p (L a) = f ((1 : ℝ) • x) at h
    rwa [one_smul] at h

/-- Use the inverse downstairs after projecting. On the interior this
is a two-sided inverse to the lifted disk map. -/
private def liftedPartial {n : ℕ} (p : E → Y) (a : PartialEquiv (Fin n → ℝ) Y)
    (ha : a.source = ball 0 1) (f : (Fin n → ℝ) → E)
    (hf : ∀ x ∈ closedBall 0 1, p (f x) = a x) : PartialEquiv (Fin n → ℝ) E where
  toFun := f
  invFun := a.symm ∘ p
  source := ball 0 1
  target := f '' ball 0 1
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x,hx,rfl⟩
    rw [comp_apply,hf _ (ball_subset_closedBall hx),a.left_inv (ha.symm ▸ hx)]
    exact hx
  left_inv' := by
    intro x hx
    rw [comp_apply,hf _ (ball_subset_closedBall hx),a.left_inv (ha.symm ▸ hx)]
  right_inv' := by
    rintro _ ⟨x,hx,rfl⟩
    rw [comp_apply,hf _ (ball_subset_closedBall hx),a.left_inv (ha.symm ▸ hx)]

/-- Weak topology on the covering space. Given a set A closed on every
lifted closed cell, project the part of its complement in a sheet W.
The inverse image of this projection in each base disk is open since it
is the union of the corresponding open subsets of the lifted disks. -/
private theorem closed_upstairs [T2Space Y] (p : E → Y) (hc : IsCoveringMap p)
    (cw : CWComplex (univ : Set Y))
    (u : ∀ n, cw.cell n → G → (Fin n → ℝ) → E)
    (hu : ∀ n j g, ContinuousOn (u n j g) (closedBall 0 1))
    (he : ∀ n j x, x ∈ closedBall 0 1 → ∀ g, p (u n j g x) = cw.map n j x)
    (ht : ∀ n j x, x ∈ closedBall 0 1 → ∀ y, cw.map n j x = p y → ∃ g, u n j g x = y)
    (A : Set E) (hA : ∀ n j g, IsClosed (A ∩ u n j g '' closedBall 0 1)) : IsClosed A := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro e heA
  obtain ⟨W,hW,hew,hp⟩ := hc.isLocalHomeomorph.isLocallyInjective e
  let B := p '' (W ∩ Aᶜ)
  have hB : IsOpen B := by
    rw [← isClosed_compl_iff]
    apply cw.closed' _ (subset_univ _)
    intro n j
    let D := closedBall (0 : Fin n → ℝ) 1
    let f : D → Y := fun x => cw.map n j x.val
    have hfc : Continuous f := continuousOn_iff_continuous_domRestrict.mp (cw.continuousOn n j)
    have hpre : IsOpen (f ⁻¹' B) := by
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨y,⟨hy,hya⟩,hye⟩ := hx
      obtain ⟨g,hg⟩ := ht n j x.val x.property y hye.symm
      let v : D → E := fun z => u n j g z.val
      have hv : Continuous v := continuousOn_iff_continuous_domRestrict.mp (hu n j g)
      refine ⟨v ⁻¹' (W ∩ (A ∩ u n j g '' closedBall 0 1)ᶜ),?_,
        (hW.inter (hA n j g).isOpen_compl).preimage hv,?_⟩
      · intro z hz
        exact ⟨v z,⟨hz.1,fun ha => hz.2 ⟨ha,z.val,z.property,rfl⟩⟩,he n j z.val z.property g⟩
      · change u n j g x.val ∈ W ∩ _
        rw [hg]
        exact ⟨hy,fun h => hya h.1⟩
    have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed (f ⁻¹' Bᶜ) := isOpen_compl_iff.mp (by
      rw [preimage_compl,compl_compl]
      exact hpre)
    have eq : f '' (f ⁻¹' Bᶜ) = Bᶜ ∩ cw.map n j '' closedBall 0 1 := by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨ha,a.val,a.property,rfl⟩
      · rintro ⟨hx,⟨a,ha,rfl⟩⟩
        exact ⟨⟨a,ha⟩,hx,rfl⟩
    rw [← eq]
    exact (hcl.isCompact.image hfc).isClosed
  refine ⟨W ∩ p ⁻¹' B,?_,hW.inter (hB.preimage hc.continuous),hew,e,⟨hew,heA⟩,rfl⟩
  rintro x ⟨hx,y,⟨hy,hya⟩,eq⟩
  exact hp hy hx eq ▸ hya

/-- Closure-finiteness upstairs follows from the compact transport
condition. For each possible face downstairs only finitely many
translates of its chosen lift can meet the given closed cell. -/
private theorem finite_frontier (p : E → Y) (r : G → E → E)
    (hk : ∀ K : Set E, IsCompact K → {g | ∃ x ∈ K, r g x ∈ K}.Finite)
    (ht : ∀ x x', p x = p x' → ∃ g, r g x = x')
    (cw : CWComplex (univ : Set Y))
    (l : ∀ n, cw.cell n → (Fin n → ℝ) → E)
    (hl : ∀ n j, ContinuousOn (l n j) (closedBall 0 1))
    (he : ∀ n j x, x ∈ closedBall 0 1 → p (l n j x) = cw.map n j x)
    (n : ℕ) (j : cw.cell n) (f : (Fin n → ℝ) → E) (hf : ContinuousOn f (closedBall 0 1))
    (pf : ∀ x ∈ closedBall 0 1, p (f x) = cw.map n j x) :
    ∃ I : ∀ m, Finset (cw.cell m × G), MapsTo f (sphere 0 1)
      (⋃ (m < n) (a ∈ I m), (r a.2 ∘ l m a.1) '' closedBall 0 1) := by
  classical
  obtain ⟨I,hI⟩ := cw.mapsTo' n j
  let K := f '' closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hf
  let L (m : ℕ) (a : cw.cell m) := K ∪ l m a '' closedBall 0 1
  have hL (m : ℕ) (a : cw.cell m) : IsCompact (L m a) :=
    hK.union ((isCompact_closedBall _ _).image_of_continuousOn (hl m a))
  let F (m : ℕ) : Set (cw.cell m × G) :=
    ⋃ a ∈ (I m : Set (cw.cell m)), Prod.mk a '' {g | ∃ x ∈ L m a, r g x ∈ L m a}
  have hF (m : ℕ) : (F m).Finite :=
    (I m).finite_toSet.biUnion fun a _ => (hk _ (hL m a)).image _
  refine ⟨fun m => (hF m).toFinset,?_⟩
  intro x hx
  have h := hI hx
  simp only [mem_iUnion,mem_image] at h
  obtain ⟨m,hm,a,ha,y,hy,hxy⟩ := h
  have hx' := sphere_subset_closedBall hx
  obtain ⟨g,hg⟩ := ht (l m a y) (f x) ((he m a y hy).trans (hxy.trans (pf x hx').symm))
  have hmem : (a,g) ∈ F m :=
    mem_iUnion_of_mem a <| mem_iUnion_of_mem (show a ∈ (I m : Set (cw.cell m)) from ha)
      ⟨g,⟨l m a y,.inr ⟨y,hy,rfl⟩,hg.symm ▸ (show f x ∈ L m a from .inl ⟨x,hx',rfl⟩)⟩,rfl⟩
  exact mem_iUnion_of_mem m <| mem_iUnion_of_mem hm (mem_iUnion_of_mem (a,g) <|
    mem_iUnion_of_mem ((hF m).mem_toFinset.mpr hmem)
    ⟨y,hy,hg⟩)

end LiftCells

open LiftCells

/-- Lift an entire CW structure to a covering with a free, properly
discontinuous group of deck transformations transitive on each fibre.
Above each cell there is one free orbit of parameterized cells. -/
theorem cover_cw [Group G] [T2Space Y] [T2Space E]
    (cw : CWComplex (univ : Set Y)) (p : E → Y) (hp : Surjective p) (hc : IsCoveringMap p)
    (r : G → E → E) (h₁ : ∀ x, r 1 x = x) (hm : ∀ g h x, r (g*h) x = r g (r h x))
    (hr : ∀ g, Continuous (r g)) (hf : ∀ g x, r g x = x → g = 1)
    (hk : ∀ K : Set E, IsCompact K → {g | ∃ x ∈ K, r g x ∈ K}.Finite)
    (he : ∀ g x, p (r g x) = p x) (ht : ∀ x x', p x = p x' → ∃ g, r g x = x') :
    ∃ d : CWComplex (univ : Set E),
      (∀ g n (i : d.cell n), ∃ j : d.cell n, ∀ x ∈ closedBall 0 1,
        r g (d.map n i x) = d.map n j x) ∧
      ∀ n, Finite (cw.cell n) → Few (fun i j : d.cell n => ∃ g, ∀ x ∈ closedBall 0 1,
        r g (d.map n i x) = d.map n j x) := by
  classical
  choose l hl pl using fun n j => lift_disk p hp hc (cw.map n j) (cw.continuousOn n j)
  let u (n : ℕ) (j : cw.cell n) (g : G) := r g ∘ l n j
  have hu (n : ℕ) (j : cw.cell n) (g : G) : ContinuousOn (u n j g) (closedBall 0 1) :=
    (hr g).comp_continuousOn (hl n j)
  have pu (n : ℕ) (j : cw.cell n) (x) (hx : x ∈ closedBall 0 1) (g : G) :
      p (u n j g x) = cw.map n j x := (he _ _).trans (pl _ _ _ hx)
  have tu (n : ℕ) (j : cw.cell n) (x) (hx : x ∈ closedBall 0 1)
      (y : E) (hy : cw.map n j x = p y) : ∃ g, u n j g x = y :=
    ht _ _ ((pl _ _ x hx).trans hy)
  let a (n : ℕ) (j : cw.cell n × G) := liftedPartial p (cw.map n j.1) (cw.source_eq n j.1)
    (u n j.1 j.2) (fun x hx => pu n j.1 x hx j.2)
  have ca (n : ℕ) (j : cw.cell n × G) : ContinuousOn (a n j).symm (a n j).target := by
    apply (cw.continuousOn_symm n j.1).comp hc.continuous.continuousOn
    rintro _ ⟨x,hx,rfl⟩
    rw [pu n j.1 x (ball_subset_closedBall hx) j.2]
    exact (cw.map n j.1).map_source ((cw.source_eq n j.1).symm ▸ hx)
  have disj : (univ : Set (Σ n, cw.cell n × G)).PairwiseDisjoint
      (fun z => a z.1 z.2 '' ball 0 1) := by
    rintro ⟨n,i,g⟩ _ ⟨m,j,h⟩ _ hne
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,ex⟩ ⟨z,hz,ez⟩
    have hxi : cw.map n i x = p y := (pu n i x (ball_subset_closedBall hx) g).symm.trans
      (congrArg p ex)
    have hzj : cw.map m j z = p y := (pu m j z (ball_subset_closedBall hz) h).symm.trans
      (congrArg p ez)
    have hbase : (⟨n,i⟩ : Σ n, cw.cell n) = ⟨m,j⟩ :=
      cw.pairwiseDisjoint'.elim_set (mem_univ _) (mem_univ _) (p y) ⟨x,hx,hxi⟩ ⟨z,hz,hzj⟩
    cases hbase
    have hxz : x = z := (cw.map n i).injOn ((cw.source_eq n i).symm ▸ hx)
      ((cw.source_eq n i).symm ▸ hz) (hxi.trans hzj.symm)
    subst z
    have eq : r g (l n i x) = r h (l n i x) := ex.trans ez.symm
    have : h⁻¹ * g = 1 := hf _ (l n i x) (by rw [hm,eq,← hm,inv_mul_cancel,h₁])
    have gh := inv_mul_eq_one.mp this
    exact hne (by rw [gh])
  have cov : (⋃ (n : ℕ) (j : cw.cell n × G), a n j '' closedBall 0 1) = univ := by
    refine eq_univ_iff_forall.mpr fun y => ?_
    have hy := cw.union'.symm ▸ mem_univ (p y)
    simp only [mem_iUnion,mem_image] at hy
    obtain ⟨n,j,x,hx,ex⟩ := hy
    obtain ⟨g,hg⟩ := tu n j x hx y ex
    exact mem_iUnion_of_mem n <| mem_iUnion_of_mem (j,g) ⟨x,hx,hg⟩
  let d : CWComplex (univ : Set E) :=
    { cell := fun n => cw.cell n × G
      map := a
      source_eq := fun _ _ => rfl
      continuousOn := fun n j => hu n j.1 j.2
      continuousOn_symm := ca
      pairwiseDisjoint' := disj
      mapsTo' := fun n j => finite_frontier p r hk ht cw l hl pl n j.1
        (u n j.1 j.2) (hu _ _ _) (fun x hx => pu n j.1 x hx j.2)
      closed' := fun A _ hA => closed_upstairs p hc cw u hu pu tu A (fun n j g => hA n (j,g))
      union' := cov }
  refine ⟨d,?_,?_⟩
  · rintro g n ⟨i,h⟩
    exact ⟨(i,g*h),fun x _ => (hm g h (l n i x)).symm⟩
  · intro n hn
    let := Fintype.ofFinite (cw.cell n)
    let code := Fintype.equivFin (cw.cell n)
    refine ⟨_,fun j => code j.1,?_⟩
    rintro ⟨i,g⟩ ⟨j,h⟩ eq
    have ij : i = j := code.injective eq
    subst j
    refine ⟨h*g⁻¹,fun x _ => ?_⟩
    change r (h*g⁻¹) (r g (l n i x)) = r h (l n i x)
    rw [← hm, inv_mul_cancel_right]

end
end Schesler
