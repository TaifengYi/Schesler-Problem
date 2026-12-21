/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
import ProductBase
import PrismProduct
import CWContractible
import SkeletonFills

open Function Topology Topology.CWComplex Set Metric

namespace Schesler.WeakProd
noncomputable section

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
  (d : CWComplex (univ : Set E)) (c : CWComplex (univ : Set Y))

theorem continuous_fst : Continuous (fst : WeakProd d c → E) := by
  apply continuous_out
  exact fun k j a _ => (d.continuousOn k a).domRestrict.comp _root_.continuous_fst

theorem continuous_snd : Continuous (snd : WeakProd d c → Y) := by
  apply continuous_out
  exact fun k j _ b => (c.continuousOn j b).domRestrict.comp _root_.continuous_snd

def toProd (x : WeakProd d c) := (x.fst,x.snd)

theorem toProd_inj : Injective (toProd d c) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

theorem continuous_toProd : Continuous (toProd d c) :=
  (continuous_fst d c).prodMk (continuous_snd d c)

variable [T2Space E] [T2Space Y]

instance : T2Space (WeakProd d c) :=
  T2Space.of_injective_continuous (toProd_inj d c) (continuous_toProd d c)

private theorem compact_charts {K : Set E} (hK : IsCompact K) :
    ∃ I : Set (Σ n, d.cell n), I.Finite ∧
    ∀ x ∈ K, ∃ i ∈ I, ∃ p : Prism.Disk i.1, d.map i.1 i.2 p = x := by
  refine ⟨_,Lowering.compact_cells (cw := d) hK,?_⟩
  intro x hx
  have ho := (Set.ext_iff.mp (iUnion_openCell_eq_complex (C := (univ : Set E))) x).mpr (mem_univ _)
  obtain ⟨n,a,h⟩ := mem_iUnion₂.mp ho
  refine ⟨⟨n,a⟩,⟨x,hx,h⟩,?_⟩
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨⟨u,ball_subset_closedBall hu⟩,rfl⟩

/-- On a compact domain it suffices to check continuity of the two projections
separately. Only finitely many pairs of closed cells are needed. -/
theorem continuous_mk {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)}
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {f : Z → E} {g : Z → Y}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => (⟨f z,g z⟩ : WeakProd d c)) := by
  obtain ⟨I,hI,hi⟩ := compact_charts d (isCompact_range hf)
  obtain ⟨J,hJ,hj⟩ := compact_charts c (isCompact_range hg)
  rw [continuous_iff_isClosed]
  intro A hA
  let H (i : Σ n, d.cell n) (j : Σ n, c.cell n) := chart d c i.2 j.2
  let T (i : Σ n, d.cell n) (j : Σ n, c.cell n) :=
    (toProd d c ∘ H i j) '' (H i j ⁻¹' A)
  have cl (i j) : IsClosed (T i j) :=
    ((hA.preimage (continuous_chart d c i.2 j.2)).isCompact.image
      ((continuous_toProd d c).comp (continuous_chart d c i.2 j.2))).isClosed
  have e : (fun z => (⟨f z,g z⟩ : WeakProd d c)) ⁻¹' A =
      (fun z => (f z,g z)) ⁻¹' (⋃ i ∈ I, ⋃ j ∈ J, T i j) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,iI,u,eu⟩ := hi _ (mem_range_self z)
      obtain ⟨j,jJ,v,ev⟩ := hj _ (mem_range_self z)
      have eq : H i j (u,v) = ⟨f z,g z⟩ := congrArg₂ WeakProd.mk eu ev
      refine mem_iUnion₂.mpr ⟨i,iI,mem_iUnion₂.mpr ⟨j,jJ,(u,v),?_,congrArg (toProd d c) eq⟩⟩
      exact mem_preimage.mpr (eq.symm ▸ mem_preimage.mp hz)
    · intro hz
      obtain ⟨i,_,hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨j,_,p,hp,ep⟩ := mem_iUnion₂.mp hz
      have eq : H i j p = ⟨f z,g z⟩ := toProd_inj d c ep
      exact mem_preimage.mpr (eq ▸ mem_preimage.mp hp)
  rw [e]
  exact (hI.isClosed_biUnion (fun i _ => hJ.isClosed_biUnion (fun j _ => cl i j))).preimage
    (hf.prodMk hg)

theorem fills [ContractibleSpace E] [ContractibleSpace Y] (m : ℕ) :
    Fills m (univ : Set (WeakProd d c)) univ := by
  intro k hk f hf _
  obtain ⟨a,u,cu,u0,u1,_⟩ := contractible_fills m k hk (fst ∘ f)
    ((continuous_fst d c).comp hf) (fun _ => mem_univ _)
  obtain ⟨b,v,cv,v0,v1,_⟩ := contractible_fills m k hk (snd ∘ f)
    ((continuous_snd d c).comp hf) (fun _ => mem_univ _)
  exact ⟨⟨a,b⟩,_,continuous_mk cu cv, fun z => congrArg₂ WeakProd.mk (u0 z) (v0 z),
    fun z => congrArg₂ WeakProd.mk (u1 z) (v1 z),fun _ => mem_univ _⟩

open Prism

variable {k j n : ℕ}

private def shape (i : PairCell d c n) : Disk n → WeakProd d c := by
  obtain ⟨a,b,rfl,x,y⟩ := i
  exact chart d c x y ∘ (combine a b).symm

private def place (n : ℕ) (i : PairCell d c n) (x : Fin n → ℝ) : WeakProd d c := by
  classical
  exact shape d c i (if h : x ∈ closedBall 0 1 then ⟨x,h⟩ else ⟨0,mem_closedBall_self zero_le_one⟩)

omit [T2Space E] [T2Space Y] in
private theorem place_disk (i : PairCell d c n) (x : Disk n) :
    place d c n i x = shape d c i x := by
  simp only [place,dite_eq_left x.property]

omit [T2Space E] [T2Space Y] in
private theorem pc (i : PairCell d c n) : ContinuousOn (place d c n i) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  suffices h : Continuous (shape d c i) from h.congr (fun z => (place_disk d c i z).symm)
  obtain ⟨a,b,rfl,x,y⟩ := i
  exact (continuous_chart d c x y).comp (combine a b).symm.continuous

omit [T2Space E] [T2Space Y] in
private theorem chart_pair (a : d.cell k) (b : c.cell j) (p : Disk k × Disk j) :
    place d c (k+j) ⟨k,j,rfl,a,b⟩ (combine k j p) = chart d c a b p := by
  rw [place_disk]
  change chart d c a b ((combine k j).symm (combine k j p)) = _
  rw [Homeomorph.symm_apply_apply]

private theorem parameter (a : d.cell k) {u : Disk k} (v : Disk k)
    (hu : u.val ∈ ball 0 1) (e : d.map k a u = d.map k a v) : u = v := by
  have hv : v.val ∈ ball 0 1 := by
    by_contra h
    have hs : v.val ∈ sphere 0 1 := by rw [← closedBall_sdiff_ball]; exact ⟨v.property,h⟩
    exact Set.disjoint_left.mp (disjoint_skeletonLT_openCell (C := (univ : Set E)) (j:=a) le_rfl)
      (cellFrontier_subset_skeletonLT (C := (univ : Set E)) k a ⟨v,hs,rfl⟩) ⟨u,hu,e⟩
  exact Subtype.ext ((d.map k a).injOn ((d.source_eq k a).symm ▸ hu)
    ((d.source_eq k a).symm ▸ hv) e)

private theorem pi' (i : PairCell d c n) (x : Fin n → ℝ) (hx : x ∈ ball 0 1)
    (z : Fin n → ℝ) (hz : z ∈ closedBall 0 1)
    (e : place d c n i x = place d c n i z) : x = z := by
  obtain ⟨k,j,rfl,a,b⟩ := i
  obtain ⟨⟨u,v⟩,eq⟩ := (combine k j).surjective ⟨x,ball_subset_closedBall hx⟩
  obtain ⟨⟨w,t⟩,eq'⟩ := (combine k j).surjective ⟨z,hz⟩
  have he := congrArg Subtype.val eq
  have he' := congrArg Subtype.val eq'
  change (combine k j (u,v)).val = x at he
  change (combine k j (w,t)).val = z at he'
  rw [← he, ← he',chart_pair,chart_pair] at e
  obtain ⟨hu,hv⟩ := (combine_open u v).mp (he.symm ▸ hx)
  have e₁ : u = w := parameter d a w hu (congrArg fst e)
  have e₂ : v = t := parameter c b t hv (congrArg snd e)
  rw [← he,← he',e₁,e₂]

private theorem pinj (n : ℕ) (i : PairCell d c n) : InjOn (place d c n i) (ball 0 1) :=
  fun x hx z hz => pi' d c i x hx z (ball_subset_closedBall hz)

omit [T2Space E] [T2Space Y] in
private theorem prod_open (i : PairCell d c n) (x : WeakProd d c) :
    x ∈ place d c n i '' ball 0 1 ↔ x.fst ∈ openCell (C := (univ : Set E)) i.k i.left ∧
      x.snd ∈ openCell (C := (univ : Set Y)) i.j i.right := by
  obtain ⟨k,j,rfl,a,b⟩ := i
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨⟨u,v⟩,eq⟩ := (combine k j).surjective ⟨z,ball_subset_closedBall hz⟩
    have he : (combine k j (u,v)).val = z := congrArg Subtype.val eq
    obtain ⟨hu,hv⟩ := (combine_open u v).mp (he.symm ▸ hz)
    rw [← he,chart_pair]
    exact ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩
  · rintro ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
    let p : Disk k := ⟨u,ball_subset_closedBall hu⟩
    let q : Disk j := ⟨v,ball_subset_closedBall hv⟩
    refine ⟨combine k j (p,q),(combine_open _ _).mpr ⟨hu,hv⟩,?_⟩
    rw [chart_pair]
    exact congrArg₂ WeakProd.mk eu ev

private theorem inverse_chart {n : ℕ} (f : (Fin n → ℝ) → WeakProd d c)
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

private def coords (i : PairCell d c n) : (Σ k, d.cell k) × (Σ j, c.cell j) :=
  (⟨i.k,i.left⟩,⟨i.j,i.right⟩)

omit [T2Space E] [T2Space Y] in
private theorem uniq {m : ℕ} {i : PairCell d c n} {i' : PairCell d c m}
    (e : coords d c i = coords d c i') :
    (⟨n,i⟩ : Σ l, PairCell d c l) = ⟨m,i'⟩ := by
  obtain ⟨k,j,rfl,a,b⟩ := i
  obtain ⟨k',j',rfl,a',b'⟩ := i'
  obtain ⟨ha,hb⟩ := Prod.mk.inj e
  obtain ⟨rfl,ha⟩ := Sigma.mk.inj ha
  obtain ⟨rfl,hb⟩ := Sigma.mk.inj hb
  cases eq_of_heq ha
  cases eq_of_heq hb
  rfl

omit [T2Space E] in
private theorem open_cover (x : E) :
    ∃ k, ∃ a : d.cell k, x ∈ openCell (C := (univ : Set E)) k a :=
  mem_iUnion₂.mp ((Set.ext_iff.mp (iUnion_openCell_eq_complex (C := (univ : Set E))) x).mpr
    (mem_univ _))

private theorem bound (a : d.cell k) (b : d.cell j) (u : Disk k)
    (h : d.map k a u ∈ openCell (C := (univ : Set E)) j b) :
    j ≤ k ∧ (u.val ∈ sphere 0 1 → j < k) := by
  constructor
  · exact le_of_not_gt fun hgt =>
      Set.disjoint_left.mp (disjoint_skeleton_openCell (C := (univ : Set E)) (j:=b)
        (ENat.natCast_lt_natCast.mpr hgt))
        (closedCell_subset_skeleton (C := (univ : Set E)) k a ⟨u,u.property,rfl⟩) h
  · intro hu
    exact lt_of_not_ge fun hge =>
      Set.disjoint_left.mp (disjoint_skeletonLT_openCell (C := (univ : Set E)) (j:=b)
        (ENat.natCast_le_natCast.mpr hge))
        (cellFrontier_subset_skeletonLT (C := (univ : Set E)) k a ⟨u,hu,rfl⟩) h

private theorem front (i : PairCell d c n) :
    ∃ J : ∀ m, Finset (PairCell d c m), MapsTo (place d c n i) (sphere 0 1)
      (⋃ (m < n) (j ∈ J m), place d c m j '' closedBall 0 1) := by
  obtain ⟨k,j,rfl,a,b⟩ := i
  have hA := Lowering.compact_cells (cw := d)
    (isCompact_closedCell (C := (univ : Set E)) (i:=a))
  have hB := Lowering.compact_cells (cw := c)
    (isCompact_closedCell (C := (univ : Set Y)) (i:=b))
  have hi (m : ℕ) : Injective (coords d c (n:=m)) :=
    fun _ _ e => eq_of_heq (Sigma.mk.inj (uniq d c e)).2
  refine ⟨fun m => ((hA.prod hB).preimage (hi m).injOn).toFinset,?_⟩
  intro z hz
  obtain ⟨⟨u,v⟩,eq⟩ := (combine k j).surjective ⟨z,sphere_subset_closedBall hz⟩
  have he : (combine k j (u,v)).val = z := congrArg Subtype.val eq
  have hs := (combine_boundary u v).mp (he.symm ▸ hz)
  obtain ⟨l,x,hx⟩ := open_cover d (d.map k a u)
  obtain ⟨r,y,hy⟩ := open_cover c (c.map j b v)
  have ⟨h₁,h₂⟩ := bound d a x u hx
  have ⟨h₃,h₄⟩ := bound c b y v hy
  have lt : l+r < k+j := hs.elim (fun h => Nat.add_lt_add_of_lt_of_le (h₂ h) h₃)
    (fun h => Nat.add_lt_add_of_le_of_lt h₁ (h₄ h))
  let t : PairCell d c (l+r) := ⟨l,r,rfl,x,y⟩
  rw [← he,chart_pair]
  simp only [mem_iUnion]
  refine ⟨l+r,lt,t,Set.Finite.mem_toFinset _ |>.mpr ?_,?_⟩
  · exact ⟨⟨_,⟨u,u.property,rfl⟩,hx⟩,⟨_,⟨v,v.property,rfl⟩,hy⟩⟩
  · exact image_mono ball_subset_closedBall ((prod_open d c t _).mpr ⟨hx,hy⟩)

omit [T2Space E] [T2Space Y] in
private theorem cl (A : Set (WeakProd d c))
    (h : ∀ n i, IsClosed (A ∩ place d c n i '' closedBall 0 1)) : IsClosed A := by
  refine isClosed_iSup_iff.mpr fun k => isClosed_iSup_iff.mpr fun j =>
    isClosed_iSup_iff.mpr fun a => isClosed_iSup_iff.mpr fun b => isClosed_coinduced.mpr ?_
  have e : chart d c a b ⁻¹' A = chart d c a b ⁻¹'
      (A ∩ place d c (k+j) ⟨k,j,rfl,a,b⟩ '' closedBall 0 1) := by
    ext p
    exact ⟨fun hp => ⟨hp,combine k j p,(combine k j p).property,chart_pair d c a b p⟩,
      fun hp => hp.1⟩
  rw [e]
  exact (h _ _).preimage (continuous_chart d c a b)

/-- CW product in the weak topology. Its cells are pairs of cells, with dimensions added. -/
instance cw : CWComplex (univ : Set (WeakProd d c)) where
  cell := PairCell d c
  map n i := (pinj d c n i).toPartialEquiv _ _
  source_eq _ _ := rfl
  continuousOn _ i := pc d c i
  continuousOn_symm n i := inverse_chart d c (place d c n i) (pc d c i) (pi' d c i) (pinj d c n i)
  pairwiseDisjoint' := by
    rintro ⟨n,i⟩ _ ⟨m,j⟩ _ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,b⟩ := (prod_open d c i x).mp hx
    obtain ⟨u,v⟩ := (prod_open d c j x).mp hy
    exact hne (uniq d c (Prod.ext (eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨_,a,u⟩))
      (eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨_,b,v⟩))))
  mapsTo' _ i := front d c i
  closed' A _ h := cl d c A h
  union' := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k,a,ha⟩ := open_cover d x.fst
    obtain ⟨j,b,hb⟩ := open_cover c x.snd
    let i : PairCell d c (k+j) := ⟨k,j,rfl,a,b⟩
    exact mem_iUnion₂.mpr ⟨k+j,i,image_mono ball_subset_closedBall
      ((prod_open d c i x).mpr ⟨ha,hb⟩)⟩

theorem pair_chart (a : d.cell k) (b : c.cell j) (p : Disk k × Disk j) :
    (cw d c).map (k+j) (⟨k,j,rfl,a,b⟩ : PairCell d c (k+j)) (combine k j p) =
      chart d c a b p := chart_pair d c a b p

theorem mem_openCell (i : PairCell d c n) (x : WeakProd d c) :
    x ∈ openCell (C := (univ : Set (WeakProd d c))) n i ↔
      x.fst ∈ openCell (C := (univ : Set E)) i.k i.left ∧
      x.snd ∈ openCell (C := (univ : Set Y)) i.j i.right := prod_open d c i x

theorem mem_skeleton (n : ℕ) (x : WeakProd d c) :
    x ∈ skeleton (univ : Set (WeakProd d c)) (n : ℕ∞) ↔
    ∃ a b : ℕ, a+b ≤ n ∧ x.fst ∈ skeleton (univ : Set E) (a : ℕ∞) ∧
      x.snd ∈ skeleton (univ : Set Y) (b : ℕ∞) := by
  simp only [mem_skeleton_iff, ENat.natCast_le_natCast]
  constructor
  · rintro ⟨m,le,i,h⟩
    obtain ⟨hx,hy⟩ := (mem_openCell d c i x).mp h
    exact ⟨i.k,i.j,i.dim.le.trans le,⟨i.k,le_rfl,i.left,hx⟩,⟨i.j,le_rfl,i.right,hy⟩⟩
  · rintro ⟨a,b,le,⟨k,hk,i,hi⟩,j,hj,t,ht⟩
    let p : PairCell d c (k+j) := ⟨k,j,rfl,i,t⟩
    exact ⟨k+j,(Nat.add_le_add hk hj).trans le,p,(mem_openCell d c p x).mpr ⟨hi,ht⟩⟩

instance [ContractibleSpace E] [ContractibleSpace Y] : ContractibleSpace (WeakProd d c) :=
  contractible_of_fills (cw d c) ⟨⟨Classical.arbitrary E,Classical.arbitrary Y⟩⟩ (fills d c)

end
end Schesler.WeakProd
