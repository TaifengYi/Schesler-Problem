/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution

@[expose] public section
open Function Topology Metric Set

namespace Schesler
noncomputable section

variable {E Y G : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace Y] [T2Space Y]

namespace DescendCells

variable (cw : CWComplex (univ : Set E)) (p : E → Y) (r : G → E → E)
    (hp : ∀ x y, p x = p y ↔ ∃ g, r g x = y)
    (ht : ∀ g n (i : cw.cell n), ∃ j : cw.cell n,
      ∀ x ∈ closedBall 0 1, r g (cw.map n i x) = cw.map n j x)

include hp ht in
omit [T2Space E] [TopologicalSpace Y] [T2Space Y] in
/-- Overlapping projected open cells agree in dimension. -/
private theorem agree_dim {n m : ℕ} (i : cw.cell n) (j : cw.cell m) {x z}
    (hx : x ∈ ball 0 1) (hz : z ∈ ball 0 1) (e : p (cw.map n i x) = p (cw.map m j z)) :
    n = m := by
  obtain ⟨g,hg⟩ := (hp _ _).mp e
  obtain ⟨i',hi⟩ := ht g n i
  have hij : (⟨n,i'⟩ : Σ k, cw.cell k) = ⟨m,j⟩ :=
    cw.pairwiseDisjoint'.elim_set (mem_univ _) (mem_univ _) (cw.map m j z)
      ⟨x,hx,(hi x (ball_subset_closedBall hx)).symm.trans hg⟩ ⟨z,hz,rfl⟩
  exact congrArg Sigma.fst hij

include hp ht in
omit [TopologicalSpace Y] [T2Space Y] in
/-- Projection identifies only identical parameters in the interiors,
and no interior point is identified with a point of a boundary of the
same dimension. The projected characteristic maps agree on the entire
closed disk whenever their interiors meet. -/
private theorem agree_disk {n : ℕ} (i j : cw.cell n) {x z}
    (hx : x ∈ ball 0 1) (hz : z ∈ closedBall 0 1)
    (e : p (cw.map n i x) = p (cw.map n j z)) :
    x = z ∧ ∀ y ∈ closedBall 0 1, p (cw.map n i y) = p (cw.map n j y) := by
  obtain ⟨g,hg⟩ := (hp _ _).mp e
  obtain ⟨k,hk⟩ := ht g n i
  have hkj : cw.map n k x = cw.map n j z := (hk x (ball_subset_closedBall hx)).symm.trans hg
  have hz' : z ∈ ball 0 1 := by
    by_contra hz'
    have hzs : z ∈ sphere 0 1 := by rw [← closedBall_sdiff_ball]; exact ⟨hz,hz'⟩
    exact Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell (C := (univ : Set E)) (j:=k) le_rfl)
      (CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set E)) n j ⟨z,hzs,rfl⟩)
      ⟨x,hx,hkj⟩
  have hij : (⟨n,k⟩ : Σ l, cw.cell l) = ⟨n,j⟩ :=
    cw.pairwiseDisjoint'.elim_set (mem_univ _) (mem_univ _) (cw.map n j z)
      ⟨x,hx,hkj⟩ ⟨z,hz',rfl⟩
  have eq : k = j := eq_of_heq (Sigma.mk.inj hij).2
  subst k
  refine ⟨(cw.map n j).injOn ((cw.source_eq n j).symm ▸ hx)
    ((cw.source_eq n j).symm ▸ hz') hkj,?_⟩
  exact fun y hy => (hp _ _).mpr ⟨g,hk y hy⟩

/-- Compactness gives an inverse continuous on the open image. Only
injectivity where one argument is interior is needed. -/
private theorem inverse_chart {n : ℕ} (f : (Fin n → ℝ) → Y)
    (hf : ContinuousOn f (closedBall 0 1))
    (hi : ∀ x ∈ ball 0 1, ∀ z ∈ closedBall 0 1, f x = f z → x = z)
    (h : InjOn f (ball 0 1)) :
    ContinuousOn (h.toPartialEquiv f (ball 0 1)).symm (h.toPartialEquiv f (ball 0 1)).target := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (closedBall 0 1 ∩ t),
    (((isCompact_closedBall _ _).inter_right ht).image_of_continuousOn
      (hf.mono inter_subset_left)).isClosed,?_⟩
  ext y
  constructor
  · rintro ⟨hy,⟨x,hx,rfl⟩⟩
    change invFunOn f (ball 0 1) (f x) ∈ t at hy
    rw [h.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x,⟨ball_subset_closedBall hx,hy⟩,rfl⟩,x,hx,rfl⟩
  · rintro ⟨⟨z,⟨hz,hzt⟩,he⟩,x,hx,rfl⟩
    have hxz := hi _ hx _ hz he.symm
    subst z
    exact ⟨show invFunOn f (ball 0 1) (f x) ∈ t by rwa [h.leftInvOn_invFunOn hx],x,hx,rfl⟩

end DescendCells
open DescendCells

/-- Descend a CW decomposition through a quotient map with fibres equal
to orbits. Cells downstairs are indexed by projected cell centres.
Finiteness is inherited dimension by dimension. -/
theorem quotient_cw (cw : CWComplex (univ : Set E))
    (p : E → Y) (hq : IsQuotientMap p) (r : G → E → E)
    (hp : ∀ x y, p x = p y ↔ ∃ g, r g x = y)
    (ht : ∀ g n (i : cw.cell n), ∃ j : cw.cell n,
      ∀ x ∈ closedBall 0 1, r g (cw.map n i x) = cw.map n j x) :
    ∃ d : CWComplex (univ : Set Y), ∀ n,
      Few (fun i j : cw.cell n => ∃ g, ∀ x ∈ closedBall 0 1,
        r g (cw.map n i x) = cw.map n j x) → Finite (d.cell n) := by
  classical
  let c (n : ℕ) (i : cw.cell n) := p (cw.map n i 0)
  let I (n : ℕ) := Set.range (c n)
  let proj (n : ℕ) (i : cw.cell n) : I n := ⟨c n i,i,rfl⟩
  let rep (n : ℕ) (i : I n) : cw.cell n := i.property.choose
  have cr (n : ℕ) (i : I n) : c n (rep n i) = i.val := i.property.choose_spec
  let f (n : ℕ) (i : I n) := p ∘ cw.map n (rep n i)
  have fc (n : ℕ) (i : I n) : ContinuousOn (f n i) (closedBall 0 1) :=
    hq.continuous.comp_continuousOn (cw.continuousOn _ _)
  have fi (n : ℕ) (i : I n) (x) (hx : x ∈ ball 0 1) (z) (hz : z ∈ closedBall 0 1)
      (e : f n i x = f n i z) : x = z :=
    (agree_disk cw p r hp ht (rep n i) (rep n i) hx hz e).1
  have inj (n : ℕ) (i : I n) : InjOn (f n i) (ball 0 1) :=
    fun x hx z hz => fi n i x hx z (ball_subset_closedBall hz)
  let a (n : ℕ) (i : I n) := (inj n i).toPartialEquiv (f n i) (ball 0 1)
  have pa (n : ℕ) (j : cw.cell n) (x) (hx : x ∈ closedBall 0 1) :
      a n (proj n j) x = p (cw.map n j x) :=
    (agree_disk cw p r hp ht (rep n (proj n j)) j
      (mem_ball_self zero_lt_one) (mem_closedBall_self zero_le_one) (cr n (proj n j))).2 x hx
  have disj : (univ : Set (Σ n, I n)).PairwiseDisjoint (fun z => a z.1 z.2 '' ball 0 1) := by
    rintro ⟨n,i⟩ _ ⟨m,j⟩ _ hne
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,ex⟩ ⟨z,hz,ez⟩
    have eq := agree_dim cw p r hp ht (rep n i) (rep m j) hx hz (ex.trans ez.symm)
    subst m
    have eq' : c n (rep n i) = c n (rep n j) :=
      (agree_disk cw p r hp ht (rep n i) (rep n j) hx (ball_subset_closedBall hz)
        (ex.trans ez.symm)).2 0 (mem_closedBall_self zero_le_one)
    rw [cr,cr] at eq'
    exact hne (congrArg (Sigma.mk n) (Subtype.ext eq'))
  have front (n : ℕ) (i : I n) :
      ∃ J : ∀ m, Finset (I m), MapsTo (a n i) (sphere 0 1)
        (⋃ (m < n) (j ∈ J m), a m j '' closedBall 0 1) := by
    obtain ⟨K,hK⟩ := cw.mapsTo' n (rep n i)
    refine ⟨fun m => (K m).image (proj m),?_⟩
    intro x hx
    have h := hK hx
    simp only [mem_iUnion,mem_image] at h ⊢
    obtain ⟨m,hm,j,hj,y,hy,e⟩ := h
    exact ⟨m,hm,proj m j,Finset.mem_image_of_mem _ hj,y,hy,(pa m j y hy).trans (congrArg p e)⟩
  have cl (A : Set Y) (hA : ∀ n i, IsClosed (A ∩ a n i '' closedBall 0 1)) : IsClosed A := by
    apply hq.isCoinducing.isClosed_preimage.mp
    apply cw.closed' _ (subset_univ _)
    intro n j
    let K := cw.map n j '' closedBall 0 1
    have hK : IsClosed K :=
      ((isCompact_closedBall _ _).image_of_continuousOn (cw.continuousOn n j)).isClosed
    have eq : p ⁻¹' A ∩ K = p ⁻¹' (A ∩ a n (proj n j) '' closedBall 0 1) ∩ K := by
      ext y
      constructor
      · rintro ⟨hy,⟨x,hx,rfl⟩⟩
        exact ⟨⟨hy,x,hx,pa n j x hx⟩,x,hx,rfl⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    rw [eq]
    exact ((hA n (proj n j)).preimage hq.continuous).inter hK
  have cov : (⋃ (n : ℕ) (i : I n), a n i '' closedBall 0 1) = univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨e,rfl⟩ := hq.surjective y
    have h := cw.union'.symm ▸ mem_univ e
    obtain ⟨n,j,x,hx,eq⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨n,proj n j,x,hx,(pa n j x hx).trans (congrArg p eq)⟩
  let d : CWComplex (univ : Set Y) :=
    { cell := fun n => ↥(I n)
      map := a
      source_eq := fun _ _ => rfl
      continuousOn := fc
      continuousOn_symm := fun n i => inverse_chart (f n i) (fc n i) (fi n i) (inj n i)
      pairwiseDisjoint' := disj
      mapsTo' := front
      closed' := fun A _ => cl A
      union' := cov }
  refine ⟨d,?_⟩
  rintro n ⟨k,b,hb⟩
  apply Finite.of_injective (fun i : I n => b (rep n i))
  intro i j hij
  obtain ⟨g,hg⟩ := hb (rep n i) (rep n j) hij
  have e : c n (rep n i) = c n (rep n j) :=
    (hp _ _).mpr ⟨g,hg 0 (mem_closedBall_self zero_le_one)⟩
  rw [cr,cr] at e
  exact Subtype.ext e

end
end Schesler
