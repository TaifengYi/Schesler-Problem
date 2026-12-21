/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
import Solution
import GeometryImports

open Function Metric Topology Topology.CWComplex Set

namespace Schesler

noncomputable section

namespace Intrinsic

variable {Y : Type} [TopologicalSpace Y] {A : Set Y} (d : CWComplex A) (n : ℕ) (i : d.cell n)

private theorem lands (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) : d.map n i x ∈ A :=
  closedCell_subset_complex (C := A) n i ⟨x,hx,rfl⟩

open scoped Classical in
private def liftChar (x : Fin n → ℝ) : A :=
  if h : x ∈ closedBall 0 1 then ⟨d.map n i x, lands d n i x h⟩ else
    ⟨d.map n i 0, lands d n i _ (mem_closedBall_self zero_le_one)⟩

private theorem liftChar_val (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) :
    (liftChar d n i x).val = d.map n i x := by
  rw [liftChar, dite_eq_left hx]

private theorem in_ball {x : Fin n → ℝ} (hx : x ∈ (d.map n i).source) : x ∈ closedBall 0 1 :=
  ball_subset_closedBall (by rwa [d.source_eq] at hx)

private def chart : PartialEquiv (Fin n → ℝ) A where
  toFun := liftChar d n i
  invFun y := (d.map n i).symm y
  source := (d.map n i).source
  target := Subtype.val ⁻¹' (d.map n i).target
  map_source' := by
    intro x hx
    change (liftChar d n i x).val ∈ (d.map n i).target
    rw [liftChar_val _ _ _ _ (in_ball _ _ _ hx)]
    exact (d.map n i).map_source hx
  map_target' := fun _ hy => (d.map n i).map_target hy
  left_inv' := by
    intro x hx
    rw [liftChar_val _ _ _ _ (in_ball _ _ _ hx), (d.map n i).left_inv hx]
  right_inv' := by
    intro y hy
    apply Subtype.ext
    rw [liftChar_val _ _ _ _ (in_ball d n i ((d.map n i).map_target hy))]
    exact (d.map n i).right_inv hy

private theorem chart_val (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) :
    (chart d n i x).val = d.map n i x := liftChar_val d n i x hx

private theorem chart_image :
    Subtype.val '' (chart d n i '' closedBall 0 1) = d.map n i '' closedBall 0 1 := by
  rw [Set.image_image]
  exact Set.image_congr (fun x hx => chart_val d n i x hx)

/-- Regard a CW complex on a subset as a CW complex on the underlying type
of that subset, preserving every parametrization on the closed disk. -/
@[instance_reducible]
def structureOnSubtype [T2Space Y] : CWComplex (Set.univ : Set A) where
  cell := d.cell
  map := chart d
  source_eq := d.source_eq
  continuousOn := fun n i => IsEmbedding.subtypeVal.continuousOn_iff.mpr
    ((d.continuousOn n i).congr (fun x hx => chart_val d n i x hx))
  continuousOn_symm := fun n i => (d.continuousOn_symm n i).comp
    continuous_subtypeVal.continuousOn (fun _ h => h)
  pairwiseDisjoint' := by
    intro ⟨n,i⟩ hn ⟨m,j⟩ hm ne
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,ex⟩ ⟨z,hz,ez⟩
    have hd := d.pairwiseDisjoint' hn hm ne
    have hy : y.val ∈ d.map n i '' ball 0 1 :=
      ⟨x,hx,(chart_val d n i x (ball_subset_closedBall hx)).symm.trans (congrArg Subtype.val ex)⟩
    exact Set.disjoint_left.mp hd hy
      ⟨z,hz,(chart_val d m j z (ball_subset_closedBall hz)).symm.trans (congrArg Subtype.val ez)⟩
  mapsTo' := by
    intro n i
    obtain ⟨J,hJ⟩ := d.mapsTo' n i
    refine ⟨J,?_⟩
    intro x hx
    specialize hJ hx
    simp only [Set.mem_iUnion, exists_prop] at hJ ⊢
    obtain ⟨m,hm,j,hj,z,hz,e⟩ := hJ
    refine ⟨m,hm,j,hj,z,hz,Subtype.ext ?_⟩
    rw [chart_val _ _ _ _ hz, chart_val _ _ _ _ (sphere_subset_closedBall hx),e]
  closed' := by
    intro B _ hB
    have cl : IsClosed (Subtype.val '' B) := by
      refine d.closed' _ (by rintro _ ⟨y,_,rfl⟩; exact y.property) ?_
      intro n i
      rw [← chart_image d n i, ← Set.image_inter Subtype.val_injective]
      exact (CWComplex.isClosed (C := A)).isClosedEmbedding_subtypeVal.isClosedMap _ (hB n i)
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      cl.preimage (continuous_subtypeVal (p := fun x => x ∈ A))
  union' := by
    apply Set.eq_univ_of_forall
    intro x
    have hx := (Set.ext_iff.mp d.union' x.val).mpr x.property
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨i,y,hy,ey⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i,y,hy,
      Subtype.ext ((chart_val d n i y hy).trans ey)⟩⟩

theorem structureOnSubtype_val [T2Space Y] (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) :
    ((structureOnSubtype d).map n i x).val = d.map n i x := chart_val d n i x hx

end Intrinsic

section Skeleton

variable {K Y : Type} [Group K] [TopologicalSpace Y] [T2Space Y]
  (cw : CWComplex (univ : Set Y))

/-- A nonempty CW complex has a zero cell, since a least positive cell
dimension would have nonempty attaching sphere and empty lower skeleton. -/
theorem has_zero_cell (hne : Nonempty Y) : Nonempty (cw.cell 0) := by
  classical
  have ex : ∃ n, Nonempty (cw.cell n) := by
    obtain ⟨y⟩ := hne
    have hy := (Set.ext_iff.mp cw.union' y).mpr (mem_univ _)
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    obtain ⟨i,_⟩ := mem_iUnion.mp hn
    exact ⟨n,⟨i⟩⟩
  obtain ⟨i⟩ := Nat.find_spec ex
  by_cases e : Nat.find ex = 0
  · exact e ▸ (show Nonempty (cw.cell (Nat.find ex)) from ⟨i⟩)
  obtain ⟨y,hy⟩ := CWComplex.nonempty_cellFrontier (C := (univ : Set Y)) e i
  obtain ⟨k,hk,j,_⟩ := CWComplex.mem_skeletonLT_iff.mp
    (CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set Y)) _ i hy)
  exact (Nat.find_min ex (ENat.natCast_lt_natCast.mp hk) ⟨j⟩).elim

theorem skeleton_nonempty (m : ℕ) (hne : Nonempty Y) :
    Nonempty ↥(skeleton (univ : Set Y) (m : ℕ∞)) := by
  obtain ⟨i⟩ := has_zero_cell cw hne
  exact ⟨⟨cw.map 0 i 0, CWComplex.mem_skeleton_iff.mpr
    ⟨0,ENat.natCast_le_natCast.mpr (Nat.zero_le _),i,
      CWComplex.map_zero_mem_openCell (C := (univ : Set Y)) 0 i⟩⟩⟩

private theorem skeleton_cell (m n : ℕ) (i : cw.cell n) :
    i ∈ (skeleton (univ : Set Y) (m : ℕ∞)).I n ↔ n ≤ m := by
  rw [skeleton,CWComplex.skeletonLT_I]
  change (n : ℕ∞) < m + 1 ↔ n ≤ m
  exact_mod_cast Nat.lt_succ_iff

/-- Restricting a free proper cellular action with finitely many cell
orbits through m to the intrinsic m-skeleton gives a finite-cell action. -/
theorem skeleton_action (r : K → Y → Y) (m : ℕ)
    (hr : (∀ y, r 1 y = y) ∧ (∀ a b y, r (a*b) y = r a (r b y)) ∧
      (∀ a, Continuous (r a)) ∧ (∀ a y, r a y = y → a = 1) ∧
      (∀ C : Set Y, IsCompact C → {a | ∃ y ∈ C, r a y ∈ C}.Finite) ∧
      (∀ a n (i : cw.cell n), ∃ j : cw.cell n, ∀ x ∈ closedBall 0 1,
        r a (cw.map n i x) = cw.map n j x) ∧
      (∀ n ≤ m, Few (fun i j : cw.cell n => ∃ a, ∀ x ∈ closedBall 0 1,
        r a (cw.map n i x) = cw.map n j x))) (hne : Nonempty Y) :
    let S := ↥(skeleton (univ : Set Y) (m : ℕ∞))
    ∃ (cw' : CWComplex (univ : Set S)) (r' : K → S → S),
      Nonempty S ∧ (∀ i > m, IsEmpty (cw'.cell i)) ∧ FiniteCellAction K cw' r' := by
  let E := skeleton (univ : Set Y) (m : ℕ∞)
  let A : Set Y := E
  let S := ↥A
  let d : CWComplex A := CWComplex.Subcomplex.instCWComplex E
  let c := Intrinsic.structureOnSubtype d
  rcases hr with ⟨r1,rm,rc,rf,rp,rt,ro⟩
  have inv (a : K) : MapsTo (r a) A A := by
    intro y hy
    obtain ⟨n,hn,i,x,hx,rfl⟩ := CWComplex.mem_skeleton_iff.mp hy
    obtain ⟨j,hj⟩ := rt a n i
    exact CWComplex.mem_skeleton_iff.mpr ⟨n,hn,j,x,hx,(hj _ (ball_subset_closedBall hx)).symm⟩
  let s : K → S → S := fun a y => ⟨r a y.val,inv a y.property⟩
  have high (n : ℕ) (hn : n > m) : IsEmpty (c.cell n) := by
    change IsEmpty ↥(E.I n)
    exact ⟨fun i => (not_le.mpr hn) ((skeleton_cell cw m n i.val).mp i.property)⟩
  have translate (a : K) (n : ℕ) (i j : E.I n)
      (hij : ∀ x ∈ closedBall 0 1, r a (cw.map n i.val x) = cw.map n j.val x) :
      ∀ x ∈ closedBall 0 1, s a (c.map n i x) = c.map n j x := by
    intro x hx
    apply Subtype.ext
    change r a ((Intrinsic.structureOnSubtype d).map n i x).val =
      ((Intrinsic.structureOnSubtype d).map n j x).val
    rw [Intrinsic.structureOnSubtype_val d n i _ hx,Intrinsic.structureOnSubtype_val d n j _ hx]
    exact hij x hx
  refine ⟨c,s,skeleton_nonempty cw m hne,high,fun y => Subtype.ext (r1 y.val),
    fun a b y => Subtype.ext (rm a b y.val),fun a =>
      ((rc a).comp continuous_subtypeVal).subtype_mk _,fun a y h =>
      rf a y.val (congrArg Subtype.val h),?_,?_,?_⟩
  · intro C hC
    refine (rp (Subtype.val '' C) (hC.image continuous_subtypeVal)).subset ?_
    rintro a ⟨y,hy,ha⟩
    exact ⟨y.val,⟨y,hy,rfl⟩,⟨s a y,ha,rfl⟩⟩
  · intro a n (i : E.I n)
    obtain ⟨j,hj⟩ := rt a n i.val
    have mem := (skeleton_cell cw m n j).mpr ((skeleton_cell cw m n i.val).mp i.property)
    exact ⟨⟨j,mem⟩,translate a n i ⟨j,mem⟩ hj⟩
  · intro n
    by_cases hn : n ≤ m
    · obtain ⟨k,f,hf⟩ := ro n hn
      refine ⟨k,fun i : E.I n => f i.val,?_⟩
      intro (i : E.I n) (j : E.I n) h
      obtain ⟨a,ha⟩ := hf i.val j.val h
      exact ⟨a,translate a n i j ha⟩
    · exact ⟨0,fun i => ((high n (not_le.mp hn)).false i).elim,fun i =>
        ((high n (not_le.mp hn)).false i).elim⟩

end Skeleton
end
end Schesler
