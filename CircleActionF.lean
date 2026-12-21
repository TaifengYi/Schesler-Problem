/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SimplexSkeleton
public import BrownMatchingBase
public import ActionAssemble
public import Compression

@[expose] public section

/-!
# Finiteness from the action on the vertices of a simplex

In degree m take the order complex of nonempty sets of at most m+1 points.
The simplex skeleton lemma gives the required connectivity. The stabiliser
of a flag contains the pointwise stabiliser of its largest face with finite
index. This argument only needs stabilisers of *nonempty* sets.
-/

open Function Finset Metric
namespace Schesler.Circle.PermLamps
noncomputable section
open FlagSpace
open scoped Classical

namespace SimplexAction
variable {J X : Type} [Group J] [LinearOrder X] (A : Data J X) {m n : ℕ}

/-- Cardinality orders every chain and makes each translated chart a chart.
The second coordinate only breaks ties between incomparable faces. -/
@[instance_reducible] def flagOrder (X : Type) : LinearOrder (Finset X) :=
  let _ : LinearOrder (Finset X) := linearOrderOfSTO WellOrderingRel
  LinearOrder.lift' (fun s : Finset X => toLex (s.card,s))
    (fun _ _ e => congrArg Prod.snd (toLex.injective e))

attribute [local instance high] flagOrder

omit [LinearOrder X] in
theorem ordered {B C : Finset X} (h : B.card < C.card) :
    @LT.lt _ (flagOrder X).toLT B C := by
  let O : LinearOrder (Finset X) := linearOrderOfSTO WellOrderingRel
  exact (@Prod.Lex.toLex_lt_toLex ℕ _ _ O.toLT (B.card,B) (C.card,C)).mpr (Or.inl h)

theorem nested (s : FlagCell (simplexRel X m) n) {i j} (h : i ≤ j) :
    s.val i ⊆ s.val j := by
  rcases (s.property i j).2.2.2.2 with he|he
  · exact he
  by_contra hn
  have hh := ordered (B:=s.val j) (C:=s.val i) (card_lt_card ⟨he,hn⟩)
  exact ((@OrderEmbedding.lt_iff_lt _ _ _ (flagOrder X).toPreorder s.val j i).mp hh).not_ge h

def moveFace (g : J) (B : Finset X) := B.image (A.go g)

theorem moveFace_one (B : Finset X) : moveFace A 1 B = B := by
  unfold moveFace
  rw [show ⇑(A.go 1) = id from funext A.unit, image_id]

theorem moveFace_mul (g h : J) (B : Finset X) :
    moveFace A (g*h) B = moveFace A g (moveFace A h B) := by
  unfold moveFace
  rw [image_image]
  exact image_congr (fun x _ => A.comp g h x)

theorem move_card (g : J) (B : Finset X) :
    (moveFace A g B).card = B.card :=
  card_image_of_injective B (A.go g).injective

theorem moves (g : J) (B C : Finset X) (h : simplexRel X m B C) :
    simplexRel X m (moveFace A g B) (moveFace A g C) :=
  ⟨h.1.image _,h.2.1.image _,(move_card A g B).le.trans h.2.2.1,
    (move_card A g C).le.trans h.2.2.2.1, h.2.2.2.2.imp image_subset_image image_subset_image⟩

def send (g : J) (s : FlagCell (simplexRel X m) n) : FlagCell (simplexRel X m) n := by
  let f i := moveFace A g (s.val i)
  have h : @StrictMono _ _ _ (flagOrder X).toPreorder f := by
    intro i j hij
    apply ordered
    simp only [f,move_card]
    have hsub := nested s hij.le
    exact card_lt_card ⟨hsub,fun k => hij.ne <| s.val.injective (Subset.antisymm hsub k)⟩
  exact ⟨@OrderEmbedding.ofStrictMono _ _ _ (flagOrder X).toPreorder _ h,
    fun i j => moves A g _ _ (s.property i j)⟩

def onFlags (m : ℕ) : ChartAction J (complex (simplexRel X m)) where
  run g := relabel _ (moves A g)
  unit x := FlagSpace.ext fun f => congrArg x.eval
    (funext fun B => congrArg f (moveFace_one A B))
  mul g h x := FlagSpace.ext fun f => congrArg x.eval
    (funext fun B => congrArg f (moveFace_mul A g h B))
  cont _ := relabel_continuous _ _
  cellular g _ s := ⟨send A g s,transport_disk _ _ (moveFace A g) _ (fun _ _ => rfl)
    (fun _ => rfl)⟩

theorem carries (g : J) (s t : FlagCell (simplexRel X m) n) :
    (∀ x ∈ closedBall 0 1, (onFlags A m).run g (disk s x) = disk t x) ↔
    ∀ i, moveFace A g (s.val i) = t.val i := by
  have hh := transport_disk s (send A g s) (moveFace A g) ((onFlags A m).run g)
    (fun _ _ => rfl) (fun _ => rfl)
  refine ⟨fun he => ?_,fun h => transport_disk _ _ (moveFace A g) _ (fun _ _ => rfl) h⟩
  have h0 : (0 : Fin n → ℝ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have e := (hh 0 h0).symm.trans (he 0 h0)
  have hs := congrArg supp e
  have hlt : ‖(0 : Fin n → ℝ)‖ < 1 := by simp
  rw [supp_disk _ hlt,supp_disk _ hlt] at hs
  have hs' : Sigma.mk n (send A g s) = Sigma.mk n t := face_injective hs
  have ht : send A g s = t := eq_of_heq (Sigma.mk.inj_iff.mp hs').2
  exact fun i => congrArg (fun u : FlagCell (simplexRel X m) n => u.val i) ht

omit [LinearOrder X] in
/-- List all vertices, padding by a vertex of the face if required. -/
private theorem list_face (C : Finset X) (hn : C.Nonempty) (hc : C.card ≤ m) :
    ∃ f : Fin m → X, ∀ x ∈ C, ∃ i, f i = x := by
  obtain ⟨y,hy⟩ := hn
  let f (i : Fin m) : X := if h : i.val < C.card then
    (C.equivFin.symm ⟨i.val,h⟩).val else y
  refine ⟨f, fun x hx => ?_⟩
  let j := C.equivFin ⟨x,hx⟩
  refine ⟨j.castLE hc,?_⟩
  change (if h : j.val < C.card then (C.equivFin.symm ⟨j.val,h⟩).val else y) = x
  rw [dite_eq_left j.isLt]
  exact congrArg Subtype.val (C.equivFin.symm_apply_apply ⟨x,hx⟩)

/-- A flag is determined by a listing of its largest face and a finite
incidence matrix showing which vertices occur in each smaller face. -/
theorem flag_orbits (ho : ∀ n : ℕ, Few (fun x y : Fin n → X =>
    ∃ g : J, ∀ i, A.go g (x i) = y i)) (m n : ℕ) : (onFlags A m).finiteOrbits n := by
  let S := FlagCell (simplexRel X m) n
  have lists (s : S) : ∃ f : Fin m → X, ∀ x ∈ s.val (Fin.last n), ∃ i, f i = x :=
    list_face _ (s.property (Fin.last n) (Fin.last n)).1
      (s.property (Fin.last n) (Fin.last n)).2.2.1
  choose f hf using lists
  obtain ⟨k,c,hc⟩ := ho m
  let mask (s : S) (i : Fin (n+1)) (j : Fin m) := decide (f s j ∈ s.val i)
  let e := Fintype.equivFin (Fin k × (Fin (n+1) → Fin m → Bool))
  refine ⟨_,fun s : S => e (c (f s),mask s),?_⟩
  intro s t he
  change S at s t
  obtain ⟨hc',hm⟩ := Prod.mk.inj (e.injective he)
  obtain ⟨g,hg⟩ := hc _ _ hc'
  refine ⟨g,(carries A g s t).mpr ?_⟩
  intro i
  have hmem (j) : f s j ∈ s.val i ↔ f t j ∈ t.val i := by
    simpa only [mask,decide_eq_decide] using congrFun (congrFun hm i) j
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨j,rfl⟩ := hf s x (nested s (Fin.le_last i) hx)
    rw [hg]
    exact (hmem j).mp hx
  · intro y hy
    obtain ⟨j,rfl⟩ := hf t y (nested t (Fin.le_last i) hy)
    exact mem_image.mpr ⟨_,(hmem j).mpr hy,hg j⟩

/-- The pointwise stabiliser of the top face lies inside the flag
stabiliser. Its cosets are distinguished by permutations of that face. -/
theorem flag_stabilizers (hs : ∀ s : Finset X, s.Nonempty → AllF (keep A s))
    (s : FlagCell (simplexRel X m) n) : AllF ((onFlags A m).fixCell (n:=n) s) := by
  let C := s.val (Fin.last n)
  let K := keep A C
  let T := (onFlags A m).fixCell (n:=n) s
  have hkt : K ≤ T := by
    intro g hg
    refine (carries A g s s).mpr (fun i => ?_)
    calc
      moveFace A g (s.val i) = (s.val i).image id :=
        image_congr fun x hx => hg x (nested s (Fin.le_last i) hx)
      _ = _ := image_id
  let ι := Subgroup.inclusion hkt
  have hc (g : T) : moveFace A g.val C = C :=
    (carries A g.val s s).mp g.property (Fin.last n)
  let r (g : T) (y : ↥C) : ↥C := ⟨A.go g.val y.val,by
    have hmem : A.go g.val y.val ∈ moveFace A g.val C :=
      mem_image_of_mem _ y.property
    rwa [hc] at hmem⟩
  have hi : ι.range.index ≠ 0 := by
    apply Subgroup.index_ne_zero_iff_finite.mpr
    apply Finite.of_injective (fun q : T ⧸ ι.range => r q.out)
    intro a b e
    rw [← Quotient.out_eq a,← Quotient.out_eq b]
    apply QuotientGroup.eq.mpr
    have hk : (a.out⁻¹ * b.out : T).val ∈ K := by
      intro y hy
      have e' : A.go a.out.val y = A.go b.out.val y :=
        congrArg Subtype.val (congrFun e ⟨y,hy⟩)
      change A.go (a.out.val⁻¹ * b.out.val) y = y
      rw [A.comp,←e',←A.comp,inv_mul_cancel,A.unit]
    exact ⟨⟨_,hk⟩,Subtype.ext rfl⟩
  have hn : C.Nonempty := (s.property (Fin.last n) (Fin.last n)).1
  exact fun k => (typeF_finite_index ι (Subgroup.inclusion_injective hkt) hi).mp (hs C hn k)

end SimplexAction

/-- A group acting with finitely many orbits on tuples of each length and
type F∞ pointwise stabilisers of nonempty finite sets is of type F∞. -/
theorem allF_of_oligo {J X : Type} [Group J] [Nonempty X] (A : Data J X)
    (ho : ∀ n : ℕ, Few (fun x y : Fin n → X => ∃ g : J, ∀ i, A.go g (x i) = y i))
    (hs : ∀ s : Finset X, s.Nonempty → AllF (keep A s)) : AllF J := by
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  intro m
  let x := Classical.arbitrary X
  have hv : simplexRel X (m+1) {x} {x} := by simp [simplexRel]
  refine action_of_compression Compress.compression _ (SimplexAction.onFlags A (m+1)) m
    ⟨vertex {x} hv⟩ (simplex_fills (Nat.succ_pos m))
    (fun n _ => SimplexAction.flag_orbits A ho (m+1) n) ?_
  intro n _ s
  exact SimplexAction.flag_stabilizers A hs (m:=m+1) (n:=n) s _

end
end Schesler.Circle.PermLamps
