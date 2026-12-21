/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
The modified back-and-forth construction in extendSeed is adapted from
Mathlib/Order/CountableDenseLinearOrder.lean, copyright (c) 2020 David Wärn.
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.GCD
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Data.Finset.Sort

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

open Finset Function

namespace Schesler

noncomputable section

/-- Integral translations and (using the given basis) integral covectors. -/
abbrev Vec (d : ℕ) := Fin d → ℤ
/-- A signed coordinate. True means negative. -/
abbrev Color (d : ℕ) := Fin d × Bool

variable {d n m : ℕ}

/-- Signed unit covector. -/
def step (a : Color d) : Vec d :=
  fun j => if a.1 = j then (if a.2 then -1 else 1) else 0

/-- The integer one-norm. -/
def weight (v : Vec d) := ∑ j, (v j).natAbs

/-- The standard integral pairing. -/
def pair (v z : Vec d) := ∑ j, v j * z j

/-- All integral vectors perpendicular to v. -/
def perp (v : Vec d) : AddSubgroup (Vec d) where
  carrier := {z | pair v z = 0}
  zero_mem' := by simp [pair]
  add_mem' := by
    intro a b ha hb
    change pair v a = 0 at ha
    change pair v b = 0 at hb
    change pair v (a+b) = 0
    simpa [pair, mul_add, sum_add_distrib, ha, hb] using congrArg₂ (· + ·) ha hb
  neg_mem' := by
    intro a ha
    change pair v a = 0 at ha
    change pair v (-a) = 0
    simp only [pair, Pi.neg_apply, mul_neg, sum_neg_distrib] at ha ⊢
    simp [ha]

/-- Primitivity expressed by an integral Bézout witness. -/
def Primitive (v : Vec d) := ∃ z, pair v z = 1

/-- No nonzero covector of weight at most m annihilates the translation group. -/
def Avoids (D : AddSubgroup (Vec d)) (m : ℕ) : Prop :=
  ∀ v : Vec d, v ≠ 0 → weight v ≤ m → ∃ z ∈ D, pair v z ≠ 0

/-- A color may never contribute negatively in the distinguished coordinate. -/
def Allowed (j : Fin d) (a : Color d) : Prop := a.1 = j → a.2 = false

/-- An ordered list of arrows at one fixed cut, allowing the empty list. The endpoints can coincide on a loop. There is at most one arrow
that fails to ascend, and that arrow has color +j. -/
structure Pattern (X : Type) [LinearOrder X] (d n : ℕ) where
  j : Fin d
  x : Fin n → X
  y : Fin n → X
  c : Fin n → Color d
  tails : Injective x
  heads : Injective y
  ok : ∀ i, Allowed j (c i)
  closeColor : ∀ i, y i ≤ x i → c i = (j,false)
  uniqueClose : ∀ i k, y i ≤ x i → y k ≤ x k → i = k

variable {X : Type} [LinearOrder X]

/-- An ordered and labelled clique. -/
abbrev Config (X : Type) [LinearOrder X] (d n : ℕ) := Pattern X d n × (Fin n → ℤ)

/-- Two configurations are related if one allowed order map moves all endpoints
simultaneously and a finite gauge and a translation give the new labels.
The gauge here is evaluated before transporting the endpoints. -/
def Move (P : Set (X ≃o X)) (D : AddSubgroup (Vec d)) (a b : Config X d n) : Prop :=
  a.1.j = b.1.j ∧ a.1.c = b.1.c ∧
  ∃ g ∈ P, (∀ i, g (a.1.x i) = b.1.x i) ∧ (∀ i, g (a.1.y i) = b.1.y i) ∧
    ∃ u : X →₀ ℤ, ∃ z ∈ D, ∀ i, b.2 i = a.2 i +
      (u (a.1.x i) - u (a.1.y i)) + pair (step (a.1.c i)) z

/-- A finite coloring with monochromatic classes contained in the relation.
For an equivalence relation this says there are finitely many classes. -/
def Few {A : Type} (r : A → A → Prop) : Prop :=
  ∃ k : ℕ, ∃ f : A → Fin k, ∀ a b, f a = f b → r a b

/-- Simultaneous endpoint transport has finitely many orbits on tuples. -/
def Oligo (P : Set (X ≃o X)) : Prop :=
  ∀ n : ℕ, Few (fun a b : (Fin n → X) × (Fin n → X) =>
    ∃ g ∈ P, (∀ i, g (a.1 i) = b.1 i) ∧ (∀ i, g (a.2 i) = b.2 i))

/-- Finitely many orbits of ordered cliques through degree m. -/
def Through (P : Set (X ≃o X)) (D : AddSubgroup (Vec d)) (m : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ m → Few (Move (n := n) P D)

/-- A collection of arrows with the same set of tails and heads. -/
def ClosedEdges {I : Type} (x y : I → X) (s : Finset I) := s.image x = s.image y

/-- The color sum over a set of arrows. -/
def signature {I : Type} (c : I → Color d) (s : Finset I) : Vec d := ∑ i ∈ s, step (c i)

section Incidence
variable {I : Type} {x y : I → X}

private theorem telescope (hx : Injective x) (hy : Injective y)
    {s : Finset I} (h : ClosedEdges x y s) (u : X → ℤ) :
    ∑ i ∈ s, (u (x i) - u (y i)) = 0 := by
  rw [sum_sub_distrib, ← sum_image hx.injOn, ← sum_image hy.injOn,
    show s.image x = s.image y from h, sub_self]

/-- The incidence system has an integral finite-support solution exactly when
the sum on every balanced subset is zero. Both endpoint maps are injective. -/
theorem gauge_criterion (hx : Injective x) (hy : Injective y)
    (s : Finset I) (a : I → ℤ) :
    (∃ u : X →₀ ℤ, ∀ i ∈ s, u (x i) - u (y i) = a i) ↔
    ∀ t ⊆ s, ClosedEdges x y t → ∑ i ∈ t, a i = 0 := by
  classical
  constructor
  · rintro ⟨u, hu⟩ t ht h
    exact (sum_congr rfl (fun i hi => (hu i (ht hi)).symm)).trans (telescope hx hy h u)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro h
    by_cases h0 : s.Nonempty
    · have sub : ∀ i ∈ s, ∃ u : X →₀ ℤ, ∀ k ∈ s.erase i, u (x k) - u (y k) = a k :=
        fun i hi => ih _ (erase_ssubset hi) (fun t ht => h t (ht.trans (erase_subset i s)))
      by_cases heq : ClosedEdges x y s
      · obtain ⟨i,hi⟩ := h0
        obtain ⟨u,hu⟩ := sub i hi
        refine ⟨u, fun k hk => ?_⟩
        by_cases hki : k = i
        · subst k
          have hsum := telescope hx hy heq u
          have hsum' := h s (Subset.refl _) heq
          rw [← sum_erase_add _ _ hi] at hsum hsum'
          rw [sum_congr rfl hu] at hsum
          exact add_left_cancel (hsum.trans hsum'.symm)
        · exact hu k (mem_erase.mpr ⟨hki,hk⟩)
      · have hns : ¬ s.image x ⊆ s.image y := by
          intro hsub
          apply heq
          apply eq_of_subset_of_card_le hsub
          rw [card_image_of_injOn hx.injOn,card_image_of_injOn hy.injOn]
        obtain ⟨v,hv,hno⟩ := not_subset.mp hns
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        obtain ⟨u,hu⟩ := sub i hi
        let w := a i + u (y i) - u (x i)
        refine ⟨u + Finsupp.single (x i) w, fun k hk => ?_⟩
        have hn : y k ≠ x i := fun e => hno (mem_image.mpr ⟨k,hk,e⟩)
        simp only [add_apply, Finsupp.single_apply, hn, ite_false, add_zero]
        by_cases hki : k = i
        · subst k
          simp only [ite_true, w]
          omega
        · have hne : x k ≠ x i := fun e => hki (hx e)
          simpa [hne] using hu k (mem_erase.mpr ⟨hki,hk⟩)
    · exact ⟨0, fun k hk => False.elim (h0 ⟨k,hk⟩)⟩

private theorem hasReturn {s : Finset I} (h : ClosedEdges x y s) (hs : s.Nonempty) :
    ∃ i ∈ s, y i ≤ x i := by
  have hn := hs.image x
  obtain ⟨i,hi,hmax⟩ := mem_image.mp ((s.image x).max'_mem hn)
  refine ⟨i,hi,?_⟩
  rw [hmax]
  exact le_max' _ _ (by rw [show s.image x = s.image y from h]; exact mem_image_of_mem _ hi)

end Incidence

private theorem solve_single (p : Pattern X d n) (s : Finset (Fin n))
    (hs : s.Nonempty) (hc : ClosedEdges p.x p.y s)
    (a : Fin n → ℤ) (ha : ∑ i ∈ s, a i = 0) :
    ∃ u : X →₀ ℤ, ∀ i, u (p.x i) - u (p.y i) = a i := by
  obtain ⟨k,hk,hret⟩ := hasReturn hc hs
  have h : ∀ t ⊆ univ.erase k, ClosedEdges p.x p.y t → ∑ i ∈ t, a i = 0 := by
    intro t ht hc'
    by_cases hn : t.Nonempty
    · obtain ⟨i,hi,hr⟩ := hasReturn hc' hn
      exact False.elim ((mem_erase.mp (ht hi)).1 (p.uniqueClose i k hr hret))
    · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨u,hu⟩ := (gauge_criterion p.tails p.heads _ a).2 h
  refine ⟨u, fun i => ?_⟩
  by_cases hi : i = k
  · subst i
    have hsum := telescope p.tails p.heads hc u
    rw [← sum_erase_add _ _ hk] at hsum ha
    rw [sum_congr rfl (fun i hi => hu i (mem_erase.mpr
      ⟨(mem_erase.mp hi).1,mem_univ i⟩))] at hsum
    exact add_left_cancel (hsum.trans ha.symm)
  · exact hu i (mem_erase.mpr ⟨hi,mem_univ _⟩)

private theorem weight_zero : weight (0 : Vec d) = 0 := by simp [weight]

private theorem stepWeight (a : Color d) : weight (step a) = 1 := by
  obtain ⟨j,b⟩ := a
  cases b <;> simp [weight,step,apply_ite Int.natAbs]

private theorem weight_add (v w : Vec d) :
    weight (v + w) ≤ weight v + weight w := by
  unfold weight
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => Int.natAbs_add_le (v i) (w i))

private theorem short {I : Type} (c : I → Color d) (s : Finset I) :
    weight (signature c s) ≤ s.card := by
  classical
  unfold signature
  induction s using Finset.induction_on with
  | empty => simp [weight_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi]
    apply (weight_add _ _).trans
    rw [stepWeight]
    omega

private theorem positive_sig (p : Pattern X d n) {s : Finset (Fin n)}
    (hs : s.Nonempty) (h : ClosedEdges p.x p.y s) :
    0 < signature p.c s p.j := by
  obtain ⟨i,hi,hm⟩ := hasReturn h hs
  unfold signature Vec
  rw [Finset.sum_apply]
  refine sum_pos' (fun k _ => ?_) ⟨i, hi, ?_⟩
  · by_cases e : (p.c k).1 = p.j
    · simp [step, e, p.ok k e]
    · simp [step, e]
  · simp [p.closeColor i hm,step]

private theorem pairSum {I : Type} (c : I → Color d) (s : Finset I) (z : Vec d) :
    pair (signature c s) z = ∑ i ∈ s, pair (step (c i)) z := by
  unfold pair signature Vec
  simp only [Finset.sum_apply, sum_mul]
  rw [sum_comm]

private theorem pair_zsmul (v z : Vec d) (k : ℤ) :
    pair v (k • z) = pair v z * k := by
  unfold pair Vec
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  ring

theorem pair_zero (v : Vec d) : pair v 0 = 0 := by simp [pair]

private theorem residueCode (D : AddSubgroup (Vec d)) (v : Vec d) :
    ∃ k : ℕ, ∃ f : ℤ → Fin k, ∀ a b, f a = f b →
      (∃ z ∈ D, pair v z ≠ 0) → ∃ z ∈ D, pair v z = b - a := by
  by_cases h : ∃ z ∈ D, pair v z ≠ 0
  · obtain ⟨z,hz,hp⟩ := h
    let f : ℤ → Fin (pair v z).natAbs :=
      fun a => ⟨(a % pair v z).toNat, by
        have := Int.emod_lt a hp
        have := Int.emod_nonneg a hp
        omega⟩
    refine ⟨_, f, fun a b he _ => ?_⟩
    have hh : a ≡ b [ZMOD pair v z] := by
      change a % pair v z = b % pair v z
      have hn := congrArg Fin.val he
      change (a % pair v z).toNat = (b % pair v z).toNat at hn
      have := Int.emod_nonneg a hp
      have := Int.emod_nonneg b hp
      omega
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hh
    exact ⟨k • z, D.zsmul_mem hz k, (pair_zsmul v z k).trans hk.symm⟩
  · exact ⟨1, fun _ => 0, fun _ _ _ h' => False.elim (h h')⟩

private theorem few_of_code {A B : Type} [Finite B] {r : A → A → Prop}
    (f : A → B) (h : ∀ a b, f a = f b → r a b) : Few r := by
  let := Fintype.ofFinite B
  exact ⟨_, fun a => (Fintype.equivFin B) (f a),
    fun a b e => h a b ((Fintype.equivFin B).injective e)⟩

/-- The finite direction. Use a finite residue alphabet for each color word
and each possible closed subset, even when the translation image is not primitive. -/
theorem finite_of_avoids {P : Set (X ≃o X)} (hp : Oligo P)
    {D : AddSubgroup (Vec d)} (hD : Avoids D m) : Through P D m := by
  classical
  intro n hn
  obtain ⟨r,shape,hshape⟩ := hp n
  choose k code hc using (fun (c : Fin n → Color d) (s : Finset (Fin n)) =>
    residueCode D (signature c s))
  let enc (a : Config X d n) :=
    (shape (a.1.x,a.1.y),a.1.j,a.1.c,fun c s => code c s (∑ i ∈ s, a.2 i))
  apply few_of_code enc
  intro a b hab
  simp only [enc, Prod.mk.injEq] at hab
  obtain ⟨he,hj,hc',hr⟩ := hab
  obtain ⟨g,hg,hx,hy⟩ := hshape _ _ he
  refine ⟨hj,hc',g,hg,hx,hy,?_⟩
  let p := a.1
  by_cases h : ∃ s : Finset (Fin n), s.Nonempty ∧ ClosedEdges p.x p.y s
  · obtain ⟨s,hs,hs'⟩ := h
    have hne : signature p.c s ≠ 0 := by
      intro eq
      have hpos := positive_sig p hs hs'
      rw [eq] at hpos
      exact (lt_irrefl (0 : ℤ)) hpos
    have hb := hD _ hne ((short p.c s).trans
      ((card_le_univ s).trans (by simpa using hn)))
    obtain ⟨z,hz,hmove⟩ := hc p.c s _ _ (congrFun (congrFun hr p.c) s) hb
    let δ := fun i => b.2 i - a.2 i - pair (step (p.c i)) z
    have hδ : ∑ i ∈ s, δ i = 0 := by
      dsimp only [δ]
      rw [sum_sub_distrib, sum_sub_distrib, ← pairSum, hmove, sub_self]
    obtain ⟨u,hu⟩ := solve_single p s hs hs' δ hδ
    refine ⟨u,z,hz,fun i => ?_⟩
    have := hu i
    dsimp only [δ,p] at this
    omega
  · have hδ : ∀ t ⊆ (univ : Finset (Fin n)), ClosedEdges p.x p.y t →
        ∑ i ∈ t, (b.2 i - a.2 i) = 0 := by
      intro t _ ht
      by_cases ht' : t.Nonempty
      · exact False.elim (h ⟨t,ht',ht⟩)
      · simp [not_nonempty_iff_eq_empty.mp ht']
    obtain ⟨u,hu⟩ := (gauge_criterion p.tails p.heads univ
      (fun i => b.2 i - a.2 i)).2 hδ
    refine ⟨u,0,D.zero_mem,fun i => ?_⟩
    rw [pair_zero]
    have := hu i (mem_univ i)
    dsimp only [p] at this
    omega

private theorem trim_weight (v : Vec d) (j : Fin d) (hj : v j ≠ 0) :
    weight (v - step (j,decide (v j < 0))) + 1 = weight v := by
  unfold weight
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add univ (fun i => (v i).natAbs)
    (mem_univ j)]
  have e : ∑ i ∈ univ.erase j, ((v - step (j,decide (v j < 0))) i).natAbs =
      ∑ i ∈ univ.erase j, (v i).natAbs := by
    refine sum_congr rfl (fun i hi => ?_)
    have h : j ≠ i := (mem_erase.mp hi).1.symm
    simp [step,h]
  rw [e]
  by_cases ht : v j < 0 <;> simp [step,ht] <;> omega

private theorem weight_pos (v : Vec d) (h : v ≠ 0) : 0 < weight v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _, Int.natAbs_pos.mpr hj⟩

private theorem spell (j : Fin d) (v : Vec d) (hj : 0 ≤ v j) (hv : weight v = n) :
    ∃ c : Fin n → Color d, (∀ i, Allowed j (c i)) ∧ signature c univ = v := by
  induction n generalizing v with
  | zero =>
    have h : v = 0 := by
      by_contra he
      have := weight_pos v he
      omega
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [signature,h]⟩
  | succ n ih =>
    have hn : v ≠ 0 := by
      intro h
      rw [h,weight_zero] at hv
      omega
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
    change v k ≠ 0 at hk
    let a : Color d := (k,decide (v k < 0))
    have ha : Allowed j a := by
      intro e
      change k = j at e
      subst k
      simp [a,not_lt.mpr hj]
    have hsub : 0 ≤ (v - step a) j := by
      by_cases h : k = j
      · subst k
        simp [a,step,not_lt.mpr hj]
        omega
      · simpa [a,step,h] using hj
    have hw : weight (v - step a) = n :=
      Nat.succ.inj ((trim_weight v k hk).trans hv)
    obtain ⟨c,hc,he⟩ := ih (v-step a) hsub hw
    refine ⟨Fin.cons a c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simpa using ha
      · simpa using hc k
    · rw [signature,Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (congrArg (step a + ·) he).trans (add_sub_cancel _ _)

private theorem word (j : Fin d) (v : Vec d) (hj : 0 < v j)
    (hv : weight v = n+1) :
    ∃ c : Fin (n+1) → Color d, (∀ i, Allowed j (c i)) ∧
      c (Fin.last n) = (j,false) ∧ signature c univ = v := by
  have h : weight (v - step (j,false)) = n := by
    have h' := trim_weight v j hj.ne'
    simp only [decide_eq_false (not_lt.mpr hj.le)] at h'
    omega
  obtain ⟨c,hc,he⟩ := spell j _ (by simp [step]; omega) h
  refine ⟨Fin.snoc c (j,false), ?_, Fin.snoc_last _ _, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [Allowed]
    · simpa using hc k
  · rw [signature,Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exact (congrArg (· + step (j,false)) he).trans (sub_add_cancel _ _)

private theorem cycleRealization (X : Type) [LinearOrder X] [Infinite X]
    (v : Vec d) (j : Fin d) (hj : 0 < v j) (hv : weight v = n+1) :
    ∃ p : Pattern X d (n+1), ClosedEdges p.x p.y univ ∧ signature p.c univ = v := by
  obtain ⟨c,hc,hend,hs⟩ := word j v hj hv
  obtain ⟨s,hcard⟩ := Infinite.exists_subset_card_eq X (n+1)
  let x := s.orderEmbOfFin hcard
  let y := fun i => x (finRotate _ i)
  have hclose : ∀ i, y i ≤ x i → i = Fin.last n := by
    rintro ⟨k,hk⟩ hle
    by_cases h : k < n
    · have e := finRotate_of_lt h
      simp only [y,e] at hle
      exact False.elim ((x.strictMono (show (⟨k,hk⟩ : Fin (n+1)) < ⟨k+1, by omega⟩
        from Nat.lt_succ_self _)).not_ge hle)
    · apply Fin.ext
      simp only [Fin.val_last]
      omega
  refine ⟨⟨j,x,y,c,x.injective,x.injective.comp (finRotate _).injective,hc,
    fun i hi => (congrArg c (hclose i hi)).trans hend,
    fun i k hi hk => (hclose i hi).trans (hclose k hk).symm⟩, ?_,hs⟩
  change univ.image x = univ.image y
  ext a
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(finRotate _).symm i, by simp [y]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨finRotate _ i, rfl⟩

private theorem obstruction {P : Set (X ≃o X)} {D : AddSubgroup (Vec d)}
    (p : Pattern X d (n+1)) (hc : ClosedEdges p.x p.y univ)
    (hD : ∀ z ∈ D, pair (signature p.c univ) z = 0) :
    ¬ Few (Move (n := n+1) P D) := by
  rintro ⟨k,f,hf⟩
  let a (t : ℤ) : Config X d (n+1) := (p, fun i => if i = 0 then t else 0)
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℤ => f (a t))
  obtain ⟨_,_,_,_,_,_,u,z,hz,h⟩ := hf (a i) (a j) he
  have hh := sum_congr (s₁ := univ) rfl (fun r _ => h r)
  dsimp only [a] at hh
  rw [sum_add_distrib, sum_add_distrib, ← pairSum, hD z hz,
    telescope p.tails p.heads hc u] at hh
  exact hij (by simpa using hh.symm)

theorem orbit_threshold [Infinite X] {P : Set (X ≃o X)} (hp : Oligo P)
    (D : AddSubgroup (Vec d)) (m : ℕ) :
    Through P D m ↔ Avoids D m := by
  refine ⟨fun hf => ?_,finite_of_avoids hp⟩
  intro v hv hw
  by_contra! h
  have aux : ∀ w : Vec d, ∀ j, 0 < w j → weight w ≤ m →
      (∀ z ∈ D, pair w z = 0) → False := by
    intro w j hj hwm hz
    have hwpos := weight_pos w (fun e => by rw [e] at hj; exact (lt_irrefl (0 : ℤ)) hj)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hwpos.ne'
    obtain ⟨p,hc,hs⟩ := cycleRealization X w j hj hn
    exact obstruction p hc (by rw [hs]; exact hz) (hf (n+1) (by omega))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  rcases lt_or_gt_of_ne hj with hlt|hgt
  · refine aux (-v) j (by simpa) (by simpa [weight]) ?_
    intro z hz
    specialize h z hz
    simp only [pair, Pi.neg_apply, neg_mul, sum_neg_distrib] at h ⊢
    simp [h]
  · exact aux v j hgt hw h

private theorem basis_pair (w : Vec d) (i : Fin d) : pair w (step (i,false)) = w i := by
  simp [pair,step, mul_ite]

private theorem pair_sub (w a b : Vec d) :
    pair w (a - b) = pair w a - pair w b := by
  simp [pair, mul_sub, sum_sub_distrib]

private theorem transverse (v w : Vec d) (h : Primitive v)
    (hker : ∀ z ∈ perp v, pair w z = 0) :
    ∃ k : ℤ, w = k • v := by
  obtain ⟨a,ha⟩ := h
  refine ⟨pair w a, ?_⟩
  funext i
  have hm : step (i,false) - v i • a ∈ perp v := by
    change pair v _ = 0
    rw [pair_sub,basis_pair,pair_zsmul,ha,one_mul,sub_self]
  have hw := hker _ hm
  rw [pair_sub,basis_pair,pair_zsmul,sub_eq_zero] at hw
  simpa [Pi.smul_apply,zsmul_eq_mul] using hw

private theorem weight_mul (v : Vec d) (k : ℤ) :
    weight (k • v) = k.natAbs * weight v := by
  simp [weight, Pi.smul_apply, Int.natAbs_mul,mul_sum]

theorem primitive_threshold [Infinite X] {P : Set (X ≃o X)} (hp : Oligo P)
    {v : Vec d} (hv : Primitive v) (m : ℕ) :
    Through P (perp v) m ↔ m < weight v := by
  rw [orbit_threshold hp]
  constructor
  · intro h
    by_contra! hm
    have hn : v ≠ 0 := by
      rintro rfl
      obtain ⟨z,hz⟩ := hv
      simp [pair] at hz
    obtain ⟨z,hz,hne⟩ := h v hn hm
    exact hne hz
  · intro hm w hw hwm
    by_contra! h
    obtain ⟨k,hk⟩ := transverse v w hv h
    have hpos : 1 ≤ k.natAbs := by
      apply Int.natAbs_pos.mpr
      rintro rfl
      exact hw (by simp [hk])
    rw [hk,weight_mul] at hwm
    exact hm.not_ge ((Nat.le_mul_of_pos_left _ hpos).trans hwm)

/-- The character with coefficients (n,1). -/
def slope (n : ℕ) : Vec 2 := fun i => if i = 0 then n else 1

theorem all_levels [Infinite X] {P : Set (X ≃o X)} (hp : Oligo P) (n m : ℕ) :
    Through P (perp (slope n)) m ↔ m ≤ n := by
  have h : Primitive (slope n) := ⟨step (1,false), by rw [basis_pair];simp [slope]⟩
  rw [primitive_threshold hp h]
  simp [weight,Fin.sum_univ_two,slope]

theorem all_translations [Infinite X] {P : Set (X ≃o X)} (hp : Oligo P) (d m : ℕ) :
    Through P (⊤ : AddSubgroup (Vec d)) m := by
  rw [orbit_threshold hp]
  intro v hv _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact ⟨step (i,false), trivial, by rw [basis_pair];exact hi⟩

/-- Projection of the subgroup fixing the arrows pointwise, including
their labels. A translation belongs if some gauge corrects its effect. -/
def Liftable (p : Pattern X d n) (z : Vec d) : Prop :=
  ∃ u : X →₀ ℤ, ∀ i, u (p.x i) - u (p.y i) + pair (step (p.c i)) z = 0

theorem stabilizer_projection (p : Pattern X d n) (z : Vec d) :
    Liftable p z ↔ ∀ s : Finset (Fin n), ClosedEdges p.x p.y s →
      pair (signature p.c s) z = 0 := by
  have h := gauge_criterion p.tails p.heads univ (fun i => -pair (step (p.c i)) z)
  simp only [mem_univ,forall_const,subset_univ,sum_neg_distrib,neg_eq_zero, ← pairSum] at h
  simpa only [Liftable,eq_neg_iff_add_eq_zero] using h

section Transport
open Order Order.PartialIso
variable [Countable X] [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X] [Nonempty X]

-- Back-and-forth with a prescribed finite seed. Adapted from Mathlib's
-- Order.iso_of_countable_dense in Order/CountableDenseLinearOrder.lean.
private theorem extendSeed (seed : PartialIso X X) :
    ∃ g : X ≃o X, ∀ a b, (a,b) ∈ seed.val → g a = b := by
  cases nonempty_encodable X
  let req : X ⊕ X → Cofinal (PartialIso X X) :=
    Sum.elim (definedAtLeft X) (definedAtRight X)
  let I := idealOfCofinals seed req
  let F a := funOfIdeal a I (cofinal_meets_idealOfCofinals _ req (.inl a))
  let G b := invOfIdeal b I (cofinal_meets_idealOfCofinals _ req (.inr b))
  have he : ∀ a b, cmp a (G b).val = cmp (F a).val b := by
    intro a b
    obtain ⟨u,hu,ha⟩ := (F a).property
    obtain ⟨v,hv,hb⟩ := (G b).property
    obtain ⟨w,_,huw,hvw⟩ := I.directed _ hu _ hv
    exact w.property (a,_) (huw ha) (_,b) (hvw hb)
  refine ⟨OrderIso.ofCmpEqCmp _ _ he, ?_⟩
  intro a b hab
  change (F a).val = b
  obtain ⟨u,hu,ha⟩ := (F a).property
  obtain ⟨w,_,huw,hsw⟩ := I.directed _ hu _ (mem_idealOfCofinals seed req)
  exact (cmp_eq_eq_iff _ _).mp ((w.property (a,_) (huw ha) (a,b) (hsw hab)).symm.trans
    (cmp_self_eq_eq _))

theorem full_order_oligo : Oligo (Set.univ : Set (X ≃o X)) := by
  classical
  intro n
  let seq (p : (Fin n → X) × (Fin n → X)) : Fin n ⊕ Fin n → X := Sum.elim p.1 p.2
  apply few_of_code (fun p i k => cmp (seq p i) (seq p k))
  intro p q he
  let seed : PartialIso X X :=
    ⟨univ.image (fun i => (seq p i,seq q i)),by
      intro a ha b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact congrFun (congrFun he i) j⟩
  obtain ⟨g,hg⟩ := extendSeed seed
  have h : ∀ i, g (seq p i) = seq q i :=
    fun i => hg _ _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  exact ⟨g, trivial,fun i => h (.inl i),fun i => h (.inr i)⟩

theorem concrete_all_levels (n m : ℕ) :
    Through (Set.univ : Set (ℚ ≃o ℚ)) (perp (slope n)) m ↔ m ≤ n :=
  all_levels full_order_oligo n m
end Transport

/-- Evaluation of a real covector on the integral translation lattice. -/
def evalR (w : Fin d → ℝ) (z : Vec d) := ∑ j, w j * (z j : ℝ)

/-- The character is nonzero on the lattice projections of the pointwise
stabilizers of every clique of size at most m, including the empty clique. -/
def Visible (X : Type) [LinearOrder X] (w : Fin d → ℝ) (m : ℕ) :=
  (∃ z, evalR w z ≠ 0) ∧ ∀ n ≤ m, ∀ p : Pattern X d n,
    ∃ z, Liftable p z ∧ evalR w z ≠ 0

/-- A real covector belongs to the real line of a given integer covector. -/
def OnLine (w : Fin d → ℝ) (v : Vec d) :=
  ∃ t : ℝ, ∀ i, w i = t * (v i : ℝ)

private theorem evalBasis (w : Fin d → ℝ) (i : Fin d) :
    evalR w (step (i,false)) = w i := by simp [evalR, step, mul_ite]

private theorem evalPair {v : Vec d} {w : Fin d → ℝ} (h : OnLine w v)
    {z : Vec d} (hz : pair v z = 0) : evalR w z = 0 := by
  obtain ⟨t,ht⟩ := h
  have e : evalR w z = t * (pair v z : ℝ) := by
    simp only [evalR, pair, Int.cast_sum, Int.cast_mul, mul_sum, ht, mul_assoc]
  rw [e,hz,Int.cast_zero,mul_zero]

private theorem separate {v : Vec d} {w : Fin d → ℝ} (hv : v ≠ 0)
    (h : ¬ OnLine w v) : ∃ z : Vec d, pair v z = 0 ∧ evalR w z ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hi' : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  by_contra! he
  apply h
  refine ⟨w i / (v i : ℝ), fun j => ?_⟩
  let z := v i • step (j,false) - v j • step (i,false)
  have hz : pair v z = 0 := by
    dsimp [z]
    rw [pair_sub,pair_zsmul,pair_zsmul,basis_pair,basis_pair,mul_comm,sub_self]
  have hv' := he z hz
  have aux (k : ℤ) (a : Vec d) : evalR w (k • a) = (k : ℝ) * evalR w a := by
    unfold evalR Vec
    rw [mul_sum]
    refine sum_congr rfl (fun r _ => ?_)
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id,Int.cast_mul]
    ring
  have aux' (a b : Vec d) : evalR w (a-b) = evalR w a - evalR w b := by
    simp [evalR,mul_sub,sum_sub_distrib]
  unfold z at hv'
  rw [aux',aux,aux,evalBasis,evalBasis,sub_eq_zero] at hv'
  rw [div_mul_eq_mul_div, eq_div_iff hi',mul_comm, hv',mul_comm]

/-- The full real stabilizer test in every degree. -/
theorem visible_iff [Infinite X] (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    Visible X w m ↔ ∀ v : Vec d, v ≠ 0 → weight v ≤ m → ¬ OnLine w v := by
  constructor
  · intro h v hv hm hl
    have aux : ∀ a : Vec d, ∀ j, 0 < a j → weight a ≤ m → OnLine w a → False := by
      intro a j hj hle hline
      have hn := weight_pos a (fun e => by rw [e] at hj; exact (lt_irrefl (0 : ℤ)) hj)
      obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      obtain ⟨p,hc,hp⟩ := cycleRealization X a j hj he
      obtain ⟨z,hz,hz'⟩ := h.2 _ (by omega : n+1 ≤ m) p
      have ht := (stabilizer_projection p z).mp hz univ hc
      rw [hp] at ht
      exact hz' (evalPair hline ht)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    change v j ≠ 0 at hj
    rcases lt_or_gt_of_ne hj with hlt|hgt
    · refine aux (-v) j (by simpa) (by simpa [weight]) ?_
      obtain ⟨t,ht⟩ := hl
      exact ⟨-t,fun i => by simp [ht i]⟩
    · exact aux v j hgt hm hl
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    have he : evalR w (step (i,false)) ≠ 0 := by rw [evalBasis]; exact hi
    refine ⟨⟨_,he⟩, fun n hn p => ?_⟩
    by_cases hex : ∃ s : Finset (Fin n), s.Nonempty ∧ ClosedEdges p.x p.y s
    · obtain ⟨s,hs,hc⟩ := hex
      have hv : signature p.c s ≠ 0 := by
        intro hv
        have hpos := positive_sig p hs hc
        rw [hv] at hpos
        exact (lt_irrefl (0 : ℤ)) hpos
      obtain ⟨z,hz,hz'⟩ := separate hv (h _ hv ((short p.c s).trans
        ((card_le_univ s).trans (by simpa using hn))))
      refine ⟨z,?_,hz'⟩
      obtain ⟨u,hu⟩ := solve_single p s hs hc (fun r => -pair (step (p.c r)) z)
        (by rw [sum_neg_distrib,← pairSum,hz,neg_zero])
      exact ⟨u,fun r => by rw [hu r,neg_add_cancel]⟩
    · refine ⟨_, (stabilizer_projection p _).mpr ?_,he⟩
      intro s hc
      have ht : ¬ s.Nonempty := fun hs => hex ⟨s,hs,hc⟩
      rw [not_nonempty_iff_eq_empty.mp ht,pairSum,sum_empty]

theorem visible_forever [Infinite X] (w : Fin d → ℝ) (hw : w ≠ 0) :
    (∀ m, Visible X w m) ↔ ∀ v : Vec d, v ≠ 0 → ¬ OnLine w v := by
  exact ⟨fun h v hv => (visible_iff w hw (weight v)).mp (h _) v hv le_rfl,
    fun h m => (visible_iff w hw m).mpr fun v hv _ => h v hv⟩

/-- Order action, with multiplication acting by composition on the left. -/
structure OrderAction (U X : Type) [Group U] [LinearOrder X] where
  go : U → (X ≃o X)
  unit : ∀ x, go 1 x = x
  comp : ∀ g h x, go (g*h) x = go g (go h x)

variable {U : Type} [Group U]

/-- Reindex finitely supported integer functions by the order action. -/
def gauges (A : OrderAction U X) : U →* MulAut (Multiplicative (X →₀ ℤ)) where
  toFun g := AddEquiv.toMultiplicative (Finsupp.domCongr (A.go g).toEquiv)
  map_one' := by
    have h : (A.go 1).toEquiv = Equiv.refl X := Equiv.ext A.unit
    rw [h, Finsupp.domCongr_refl]
    rfl
  map_mul' g k := by
    have h : (A.go (g*k)).toEquiv = (A.go k).toEquiv.trans (A.go g).toEquiv :=
      Equiv.ext (A.comp g k)
    rw [h, ← Finsupp.domCongr_trans]
    rfl

/-- The restricted permutational wreath product with infinite cyclic lamps. -/
abbrev Wreath (A : OrderAction U X) := Multiplicative (X →₀ ℤ) ⋊[gauges A] U
/-- The group acting on the arrows, including all global translations. -/
abbrev Actors (A : OrderAction U X) (d : ℕ) := Wreath A × Multiplicative (Vec d)

/-- The finitely supported gauge component of an actor. -/
def B {A : OrderAction U X} (g : Actors A d) : X →₀ ℤ := g.1.left.toAdd
/-- The translation component of an actor. -/
def Z {A : OrderAction U X} (g : Actors A d) : Vec d := g.2.toAdd

theorem B_mul {A : OrderAction U X} (g h : Actors A d) (x : X) :
    B (g*h) x = B g x + B h ((A.go g.1.right).symm x) := by
  change B g x + Finsupp.domCongr (A.go g.1.right).toEquiv (B h) x = _
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  rfl

/-- The actual vertex set at a fixed cut. Loops in the arrows are vertices,
while the graph on these vertices is simple. -/
structure Arrow (X : Type) [LinearOrder X] (d : ℕ) where
  j : Fin d
  x : X
  y : X
  c : Color d
  k : ℤ
  ok : Allowed j c
  close : y ≤ x → c = (j,false)

@[ext] theorem Arrow.ext {a b : Arrow X d} (hj : a.j = b.j)
    (hx : a.x = b.x) (hy : a.y = b.y) (hc : a.c = b.c) (hk : a.k = b.k) : a = b := by
  cases a
  cases b
  simp only at hj hx hy hc hk
  subst_vars
  rfl

/-- Pairwise compatibility of vertices. -/
def Adj (a b : Arrow X d) : Prop :=
  a.j = b.j ∧ a.x ≠ b.x ∧ a.y ≠ b.y ∧ (a.x < a.y ∨ b.x < b.y)

/-- Reindex endpoints and shift the label by the gauge difference and the signed translation. -/
def shift (A : OrderAction U X) (g : Actors A d) (a : Arrow X d) : Arrow X d where
  j := a.j
  x := A.go g.1.right a.x
  y := A.go g.1.right a.y
  c := a.c
  k := a.k + (B g (A.go g.1.right a.x) - B g (A.go g.1.right a.y)) + pair (step a.c) (Z g)
  ok := a.ok
  close h := a.close ((A.go g.1.right).le_iff_le.mp h)

theorem shift_one (A : OrderAction U X) (a : Arrow X d) : shift A 1 a = a := by
  have hb : (B (1 : Actors A d)) = 0 := rfl
  have hz : (Z (1 : Actors A d)) = 0 := rfl
  ext <;> simp [shift,A.unit,hb,hz,pair_zero]

theorem shift_mul (A : OrderAction U X) (g h : Actors A d) (a : Arrow X d) :
    shift A (g*h) a = shift A g (shift A h a) := by
  have hz : Z (g*h) = Z g + Z h := rfl
  have he : (g*h).1.right = g.1.right * h.1.right := rfl
  ext <;> simp only [shift,he,A.comp,hz,B_mul, OrderIso.symm_apply_apply]
  simp only [pair,Pi.add_apply,mul_add,sum_add_distrib]
  ring

/-- An action by automorphisms on an undirected simple graph. -/
structure GraphAction (H V : Type) [Group H] where
  edge : V → V → Prop
  sym : ∀ a b, edge a b → edge b a
  irr : ∀ a, ¬edge a a
  act : H → V → V
  one : ∀ a, act 1 a = a
  mul : ∀ g h a, act (g*h) a = act g (act h a)
  preserve : ∀ g a b, edge a b → edge (act g a) (act g b)

/-- The simple graph on arrows together with its action. -/
def arrows (A : OrderAction U X) (d : ℕ) : GraphAction (Actors A d) (Arrow X d) where
  edge := Adj
  sym _ _ h := ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩
  irr _ h := h.2.1 rfl
  act := shift A
  one := shift_one A
  mul := shift_mul A
  preserve g a b h := by
    let e := A.go g.1.right
    exact ⟨h.1, (fun hxy => h.2.1 (e.injective hxy)), (fun hxy => h.2.2.1 (e.injective hxy)),
      h.2.2.2.imp (fun hh => e.strictMono hh) (fun hh => e.strictMono hh)⟩

variable {H V : Type} [Group H]

/-- Ordered cliques. Pairwise adjacency implies distinctness. -/
def Cliques (L : GraphAction H V) (n : ℕ) :=
  {a : Fin n → V // ∀ i k, i ≠ k → L.edge (a i) (a k)}

/-- The two ordered cliques belong to the same K-orbit. -/
def Related (L : GraphAction H V) (K : Subgroup H) (a b : Cliques L n) :=
  ∃ g ∈ K, ∀ i, L.act g (a.val i) = b.val i

/-- Finitely many K-orbits of ordered cliques in every size at most m. -/
def OrbitTest (L : GraphAction H V) (K : Subgroup H) (m : ℕ) :=
  ∀ n : ℕ, n ≤ m → Few (Related (n:=n) L K)

/-- All actors with translation in D. -/
def over (A : OrderAction U X) (D : AddSubgroup (Vec d)) : Subgroup (Actors A d) where
  carrier := {g | Z g ∈ D}
  one_mem' := D.zero_mem
  mul_mem' {g h} hg hh := D.add_mem (show Z g ∈ D from hg) (show Z h ∈ D from hh)
  inv_mem' {g} hg := D.neg_mem (show Z g ∈ D from hg)

def arrowAt (a : Config X d n) (i : Fin n) : Arrow X d :=
  ⟨a.1.j,a.1.x i,a.1.y i,a.1.c i,a.2 i,a.1.ok i,a.1.closeColor i⟩

def listClique (A : OrderAction U X) (a : Config X d n) : Cliques (arrows A d) n :=
  ⟨arrowAt a,fun i k he =>
    ⟨rfl,(fun eh => he (a.1.tails eh)),(fun eh => he (a.1.heads eh)),by
      by_contra! h
      exact he (a.1.uniqueClose i k h.1 h.2)⟩⟩

private theorem list_surj (A : OrderAction U X) (hd : 0 < d) :
    Surjective (listClique (d:=d) (n:=n) A) := by
  intro a
  let f := a.val
  have adj : ∀ i k, i ≠ k → Adj (f i) (f k) := a.property
  have hj : ∃ j : Fin d, ∀ i, (f i).j = j := by
    by_cases hn : 0 < n
    · let u : Fin n := ⟨0,hn⟩
      exact ⟨(f u).j, fun i => if he : i = u then by rw [he] else (adj i u he).1⟩
    · exact ⟨⟨0,hd⟩,fun i => False.elim (hn (Nat.zero_lt_of_lt i.isLt))⟩
  obtain ⟨j,hj⟩ := hj
  let p : Pattern X d n := {
    j := j, x := fun i => (f i).x, y := fun i => (f i).y, c := fun i => (f i).c
    tails := fun {i k} he => by by_contra h;exact (adj i k h).2.1 he
    heads := fun {i k} he => by by_contra h;exact (adj i k h).2.2.1 he
    ok := fun i => by rw [← hj i];exact (f i).ok
    closeColor := fun i h => by rw [← hj i];exact (f i).close h
    uniqueClose := fun i k hi hk => by
      by_contra h
      exact (adj i k h).2.2.2.elim (not_lt_of_ge hi) (not_lt_of_ge hk) }
  refine ⟨(p,fun i => (f i).k), Subtype.ext ?_⟩
  funext i
  exact Arrow.ext (hj i).symm rfl rfl rfl rfl

private theorem move_related (A : OrderAction U X) (D : AddSubgroup (Vec d))
    (a b : Config X d n) :
    Move (Set.range A.go) D a b ↔
    a.1.j = b.1.j ∧ Related (arrows A d) (over A D) (listClique A a) (listClique A b) := by
  constructor
  · rintro ⟨hj,hc,g,⟨r,rfl⟩,hx,hy,u,z,hz,hk⟩
    let v := Finsupp.domCongr (A.go r).toEquiv u
    let γ : Actors A d := (⟨Multiplicative.ofAdd v,r⟩,Multiplicative.ofAdd z)
    have hb (x : X) : B γ (A.go r x) = u x := by
      change Finsupp.domCongr (A.go r).toEquiv u ((A.go r).toEquiv x) = u x
      rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]
    refine ⟨hj, γ, hz, fun i => Arrow.ext hj (hx i) (hy i) (congrFun hc i) ?_⟩
    change a.2 i + (B γ (A.go r (a.1.x i)) - B γ (A.go r (a.1.y i))) +
      pair (step (a.1.c i)) z = b.2 i
    rw [hb,hb,hk i]
  · rintro ⟨hj,g,hg,h⟩
    let r := g.1.right
    let u := Finsupp.domCongr (A.go r).toEquiv.symm (B g)
    have hu (x : X) : u x = B g (A.go r x) := by
      unfold u
      rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
      rfl
    refine ⟨hj,funext (fun i => congrArg Arrow.c (h i)),A.go r,⟨r,rfl⟩,
      fun i => congrArg Arrow.x (h i),fun i => congrArg Arrow.y (h i),
      u,Z g,hg,fun i => ?_⟩
    rw [hu,hu]
    exact (congrArg Arrow.k (h i)).symm

theorem action_test (A : OrderAction U X) (hd : 0 < d) (D : AddSubgroup (Vec d)) (m : ℕ) :
    OrbitTest (arrows A d) (over A D) m ↔ Through (Set.range A.go) D m := by
  classical
  constructor
  · intro h n hn
    obtain ⟨k,f,hf⟩ := h n hn
    apply few_of_code (fun a => (a.1.j, f (listClique A a)))
    intro a b e
    obtain ⟨hj,he⟩ := Prod.mk.inj e
    exact (move_related A D a b).mpr ⟨hj,hf _ _ he⟩
  · intro h n hn
    obtain ⟨k,f,hf⟩ := h n hn
    let l := listClique (n:=n) (d:=d) A
    let g := surjInv (list_surj (n:=n) A hd)
    have hg : ∀ b, l (g b) = b := surjInv_eq (list_surj (n:=n) A hd)
    refine ⟨k,fun b => f (g b),fun a b e => ?_⟩
    have ht : Related (arrows A d) (over A D) (l (g a)) (l (g b)) :=
      ((move_related A D _ _).mp (hf _ _ e)).2
    rwa [hg,hg] at ht

theorem graph_threshold [Infinite X] (A : OrderAction U X) (hp : Oligo (Set.range A.go))
    (hd : 0 < d) (D : AddSubgroup (Vec d)) (m : ℕ) :
    OrbitTest (arrows A d) (over A D) m ↔ Avoids D m :=
  (action_test A hd D m).trans (orbit_threshold hp D m)

/-- Relations of the right-angled Artin group, as words in a free group. -/
def relations (L : GraphAction H V) : Set (FreeGroup V) :=
  {r | ∃ a b, L.edge a b ∧ r =
    FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹}

/-- The group presented by the vertex generators and edge commutators. -/
abbrev RAAG (L : GraphAction H V) := PresentedGroup (relations L)

/-- The canonical generator labelled by a vertex. -/
def letter (L : GraphAction H V) (a : V) : RAAG L := PresentedGroup.of a

theorem commute_letter (L : GraphAction H V) {a b : V} (he : L.edge a b) :
    letter L a * letter L b * (letter L a)⁻¹ * (letter L b)⁻¹ = 1 := by
  have e := PresentedGroup.one_of_mem (rels:=relations L)
    (x:=FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹)
    ⟨a,b,he,rfl⟩
  simp only [map_mul,map_inv] at e
  exact e

/-- The homomorphism induced on the presented group by an actor. -/
def permute (L : GraphAction H V) (g : H) : RAAG L →* RAAG L :=
  PresentedGroup.toGroup (f:= fun x => letter L (L.act g x)) (by
    rintro r ⟨a,b,he,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    exact commute_letter L (L.preserve g a b he))

theorem perm_letter (L : GraphAction H V) (g : H) (a : V) :
    permute L g (letter L a) = letter L (L.act g a) :=
  PresentedGroup.toGroup.of _

theorem perm_one (L : GraphAction H V) : permute L 1 = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  change permute L 1 (letter L a) = letter L a
  rw [perm_letter, L.one]

theorem perm_mul (L : GraphAction H V) (g h : H) :
    (permute L g).comp (permute L h) = permute L (g*h) := by
  apply PresentedGroup.ext
  intro a
  change permute L g (permute L h (letter L a)) = permute L (g*h) (letter L a)
  rw [perm_letter,perm_letter,perm_letter,L.mul]

/-- The action on the presented group by permutation of its generators. -/
def artinAction (L : GraphAction H V) : H →* MulAut (RAAG L) where
  toFun g := MonoidHom.toMulEquiv (permute L g) (permute L g⁻¹)
    (by rw [perm_mul,inv_mul_cancel,perm_one]) (by rw [perm_mul,mul_inv_cancel,perm_one])
  map_one' := MulEquiv.ext fun x => DFunLike.congr_fun (perm_one L) x
  map_mul' g h := MulEquiv.ext fun x => (DFunLike.congr_fun (perm_mul L g h) x).symm

/-- The semidirect product of the Artin group by the acting group. -/
abbrev ProductGroup (L : GraphAction H V) := RAAG L ⋊[artinAction L] H

/-- The single ambient group over a linearly ordered endpoint set. -/
abbrev Ambient (A : OrderAction U X) (d : ℕ) := ProductGroup (arrows A d)

/-- An integral character of the acting group obtained from translation coordinates. -/
def coord (A : OrderAction U X) (v : Vec d) : Actors A d →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (pair v (Z g))
  map_one' := congrArg Multiplicative.ofAdd (pair_zero v)
  map_mul' g h := by
    change Multiplicative.ofAdd (pair v (Z g + Z h)) =
      Multiplicative.ofAdd (pair v (Z g) + pair v (Z h))
    simp [pair,mul_add,sum_add_distrib]

/-- The integral character defined on the whole Artin semidirect product. -/
def character (A : OrderAction U X) (v : Vec d) : Ambient A d →* Multiplicative ℤ :=
  (coord A v).comp SemidirectProduct.rightHom

theorem character_onto (A : OrderAction U X) {v : Vec d} (hv : Primitive v) :
    Surjective (character A v) := by
  obtain ⟨w,hw⟩ := hv
  intro k
  refine ⟨⟨1,1,Multiplicative.ofAdd (k.toAdd • w)⟩,?_⟩
  change Multiplicative.ofAdd (pair v (k.toAdd • w)) = k
  rw [pair_zsmul,hw,one_mul]
  rfl

theorem coord_kernel (A : OrderAction U X) (v : Vec d) :
    (coord A v).ker = over A (perp v) := by ext; rfl

theorem epimorphism_and_orbits [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (n : ℕ) :
    Surjective (character A (slope n)) ∧
    ∀ m, OrbitTest (arrows A 2) (coord A (slope n)).ker m ↔ m ≤ n := by
  refine ⟨character_onto A ⟨step (1,false), by rw [basis_pair];simp [slope]⟩,fun m => ?_⟩
  rw [coord_kernel,action_test A (by decide : 0 < 2)]
  exact all_levels hp n m

/-- Homotopical finiteness in the ordinary CW sense. There is a connected
Hausdorff CW space with fundamental group G, a contractible covering space,
and finitely many cells in each dimension at most m. -/
def TypeF (G : Type) [Group G] (m : ℕ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (_ : ConnectedSpace Y) (cw : Topology.CWComplex (Set.univ : Set Y)),
    (∀ i ≤ m, Finite (cw.cell i)) ∧
    (∃ y : Y, Nonempty (FundamentalGroup Y y ≃* G)) ∧
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : ContractibleSpace E)
      (p : E → Y), Surjective p ∧ IsCoveringMap p

/-- Type F in every finite degree, allowing a separate witness in each degree. -/
def AllF (G : Type) [Group G] := ∀ m, TypeF G m

/-- Subgroup fixing a tuple of graph vertices pointwise, restricted to K. -/
def pointFix (L : GraphAction H V) (K : Subgroup H) (a : Fin n → V) : Subgroup H where
  carrier := {g | g ∈ K ∧ ∀ i, L.act g (a i) = a i}
  one_mem' := ⟨K.one_mem,fun _ => L.one _⟩
  mul_mem' {g h} hg hh := ⟨K.mul_mem hg.1 hh.1,fun i => by rw [L.mul,hh.2 i,hg.2 i]⟩
  inv_mem' {g} hg := ⟨K.inv_mem hg.1,fun i => by
    calc
      _ = L.act g⁻¹ (L.act g (a i)) := congrArg (L.act g⁻¹) (hg.2 i).symm
      _ = _ := by rw [← L.mul,inv_mul_cancel,L.one]⟩

/-- Finite-set stabilizer with zero lamps on the marked set. -/
def marked (A : OrderAction U X) (s : Finset X) : Subgroup (Wreath A) where
  carrier := {g | ∀ x ∈ s, A.go g.right x = x ∧ g.left.toAdd x = 0}
  one_mem' x _ := ⟨A.unit x,rfl⟩
  mul_mem' {g h} hg hh := by
    intro x hx
    change A.go (g.right * h.right) x = x ∧ B (((g,1) : Actors A 1)*(h,1)) x = 0
    rw [A.comp,(hh x hx).1,(hg x hx).1,B_mul]
    have e : (A.go g.right).symm x = x :=
      (A.go g.right).symm_apply_eq.mpr (hg x hx).1.symm
    change x = x ∧ g.left.toAdd x + h.left.toAdd ((A.go g.right).symm x) = 0
    rw [e,(hg x hx).2,(hh x hx).2,add_zero]
    exact ⟨rfl,rfl⟩
  inv_mem' {g} hg := by
    intro x hx
    have he : A.go g.right⁻¹ x = x := by
      calc
        _ = A.go g.right⁻¹ (A.go g.right x) := congrArg _ (hg x hx).1.symm
        _ = _ := by rw [← A.comp,inv_mul_cancel,A.unit]
    refine ⟨he,?_⟩
    have e : (A.go g.right).symm x = x :=
      (A.go g.right).symm_apply_eq.mpr (hg x hx).1.symm
    have h := B_mul (A:=A) (d:=1) (g,1) (g⁻¹,1) x
    rw [Prod.mk_mul_mk, mul_inv_cancel] at h
    change 0 = g.left.toAdd x + (g⁻¹).left.toAdd ((A.go g.right).symm x) at h
    rw [e,(hg x hx).2,zero_add] at h
    exact h.symm

/-- An intermediate statement derived from OrderInput and ArtinCriterion.\nAn infinite ordered action with oligomorphic
tuples and F-infinity marked lamp groups. The interval action of Thompson F
on the interior dyadic points is the intended instance. -/
def OrderedSeed : Prop :=
  ∃ (X U : Type) (_ : LinearOrder X) (_ : Infinite X) (_ : Group U)
    (A : OrderAction U X), Oligo (Set.range A.go) ∧ ∀ s : Finset X, AllF (marked A s)

/-- The graph-wreath finiteness criterion for
cyclic vertex groups, applied to the preimage of a kernel in the acting group.
This hypothesis is quantified over arbitrary graphs and actions. -/
def ArtinCriterion : Prop :=
  ∀ (H V : Type) [Group H] (L : GraphAction H V) (χ : H →* Multiplicative ℤ),
    (∀ n, ∀ a : Fin n → V, AllF (pointFix L χ.ker a)) →
    ∀ m, TypeF (χ.comp (SemidirectProduct.rightHom : ProductGroup L →* H)).ker m ↔
      OrbitTest L χ.ker m

/-- The group-theoretic existence statement, with epimorphisms on the
ambient group. This suffices for 21.119 since the group has index one. -/
def SingleGroup : Prop :=
  ∃ (G : Type) (_ : Group G), AllF G ∧ ∀ n : ℕ, ∃ χ : G →* Multiplicative ℤ,
    Surjective χ ∧ TypeF χ.ker n ∧ ¬ TypeF χ.ker (n+1)
private theorem typeF_equiv {G K : Type} [Group G] [Group K] (e : G ≃* K)
    (h : TypeF G m) : TypeF K m := by
  obtain ⟨Y,t,t2,conn,cw,hc,⟨y,⟨f⟩⟩,he⟩ := h
  exact ⟨Y,t,t2,conn,cw,hc,⟨y,⟨f.trans e⟩⟩,he⟩

section ProductLemmas
variable {M N : Type} [Group M] [Group N]

private def singletonGraph (M : Type) [Group M] : GraphAction M Unit where
  edge _ _ := False
  sym _ _ h := h
  irr _ := id
  act _ x := x
  one _ := rfl
  mul _ _ _ := rfl
  preserve _ _ _ h := h

private def oneGenerator (M : Type) [Group M] :
    RAAG (singletonGraph M) ≃* Multiplicative ℤ := by
  let L := singletonGraph M
  let f : RAAG L →* Multiplicative ℤ := PresentedGroup.toGroup
    (f := fun _ : Unit => Multiplicative.ofAdd (1 : ℤ))
    (by rintro _ ⟨x,y,h,_⟩;exact False.elim h)
  let g : Multiplicative ℤ →* RAAG L := MonoidHom.mk' (fun t => letter L () ^ t.toAdd)
    (fun _ _ => zpow_add _ _ _)
  have hf (x : Unit) : f (letter L x) = Multiplicative.ofAdd 1 :=
    PresentedGroup.toGroup.of _
  apply f.toMulEquiv g
  · apply PresentedGroup.ext
    intro x
    change g (f (letter L x)) = letter L x
    rw [hf]
    exact zpow_one _
  · apply MonoidHom.ext
    intro z
    change f (letter L () ^ z.toAdd) = z
    rw [map_zpow,hf]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow]
    change z.toAdd • (1 : ℤ) = z.toAdd
    simp

private theorem product_int (crit : ArtinCriterion) (h : AllF M) : AllF (Multiplicative ℤ × M) := by
  let L := singletonGraph M
  let f : M →* Multiplicative ℤ := 1
  have hf : ∀ k, ∀ a : Fin k → Unit, AllF (pointFix L f.ker a) := by
    intro k a
    have H : pointFix L f.ker a = ⊤ := by
      ext x
      exact iff_of_true ⟨rfl,fun _ => rfl⟩ trivial
    rw [H]
    exact fun m => typeF_equiv Subgroup.topEquiv.symm (h m)
  have ht : artinAction L = 1 := by
    apply MonoidHom.ext
    intro x
    have e : permute L x = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro a
      exact perm_letter L x a
    exact MulEquiv.ext (fun y => DFunLike.congr_fun e y)
  intro m
  have hm : OrbitTest L f.ker m := by
    intro n _
    exact ⟨1,fun _ => 0,fun _ _ _ => ⟨1,rfl,fun _ => Subsingleton.elim _ _⟩⟩
  have hp := (crit _ _ _ _ hf m).mpr hm
  have he : (f.comp (SemidirectProduct.rightHom : ProductGroup L →* M)).ker = ⊤ := by
    ext
    exact iff_of_true rfl trivial
  rw [he] at hp
  have hh := typeF_equiv Subgroup.topEquiv hp
  rw [ht] at hh
  exact typeF_equiv (SemidirectProduct.mulEquivProd.trans
    ((oneGenerator M).prodCongr (MulEquiv.refl M))) hh

private theorem centralStep (crit : ArtinCriterion) (p : M →* Multiplicative ℤ)
    (hc : ∀ a, ∃ b, p b = p a ∧ ∀ t, Commute b t)
    (hk : AllF p.ker) : AllF M := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α:=p.range)
  obtain ⟨a,ha⟩ := u.property
  obtain ⟨b,hb,hc'⟩ := hc a
  have hgen : ∀ t, ∃ k : ℤ, p b ^ k = p t := by
    intro t
    obtain ⟨k,hk'⟩ := Subgroup.mem_zpowers_iff.mp (hu ⟨p t,t,rfl⟩)
    rw [hb,ha]
    exact ⟨k,congrArg Subtype.val hk'⟩
  by_cases h1 : p b = 1
  · have H : p.ker = ⊤ := by
      ext t
      obtain ⟨k,he⟩ := hgen t
      rw [h1,one_zpow] at he
      exact iff_of_true he.symm trivial
    rw [H] at hk
    exact fun m => typeF_equiv Subgroup.topEquiv (hk m)
  let e : Multiplicative ℤ × p.ker →* M := MonoidHom.mk'
    (fun x => b ^ x.1.toAdd * x.2.val) (by
      intro x y
      change b ^ (x.1.toAdd + y.1.toAdd) * (x.2.val * y.2.val) = _
      rw [zpow_add]
      have hc'' := ((hc' x.2.val).zpow_left y.1.toAdd).eq
      rw [mul_assoc, ← mul_assoc (b ^ y.1.toAdd), hc'',mul_assoc, ← mul_assoc])
  have hinj : Injective e := by
    rintro ⟨k,x⟩ ⟨l,y⟩ he
    change b ^ k.toAdd * x.val = b ^ l.toAdd * y.val at he
    have hh := congrArg p he
    rw [map_mul,map_mul,map_zpow,map_zpow,show p x.val = 1 from x.property,
      show p y.val = 1 from y.property,mul_one,mul_one] at hh
    have hn : (p b).toAdd ≠ 0 := fun h => h1 (congrArg Multiplicative.ofAdd h)
    have hmul := congrArg Multiplicative.toAdd hh
    simp only [toAdd_zpow,zsmul_eq_mul,Int.cast_id] at hmul
    have hkl : k = l := Multiplicative.toAdd.injective (mul_right_cancel₀ hn hmul)
    subst l
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  have hsur : Surjective e := by
    intro t
    obtain ⟨k,hk'⟩ := hgen t
    have ht : (b ^ k)⁻¹ * t ∈ p.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,hk',inv_mul_cancel]
    exact ⟨(Multiplicative.ofAdd k,⟨_,ht⟩),mul_inv_cancel_left _ _⟩
  exact fun m => typeF_equiv (MulEquiv.ofBijective e ⟨hinj,hsur⟩) (product_int crit hk m)

private theorem manySteps (crit : ArtinCriterion) (hN : AllF N) {I : Type}
    (s : Finset I) (j : N →* M) (q : M →* Multiplicative (I → ℤ))
    (hj : Injective j) (hc : ∀ a, ∃ b, q b = q a ∧ ∀ t, Commute b t)
    (he : ∀ a, (∀ i ∈ s, (q a).toAdd i = 0) ↔ ∃ b, j b = a) : AllF M := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    have hs : Surjective j := fun a => (he a).mp (by simp)
    exact fun m => typeF_equiv (MulEquiv.ofBijective j ⟨hj,hs⟩) (hN m)
  | @insert i s _ ih =>
    let f : Multiplicative (I → ℤ) →* Multiplicative ℤ :=
      MonoidHom.mk' (fun a => Multiplicative.ofAdd (a.toAdd i)) (fun _ _ => rfl)
    let p := f.comp q
    have hp : ∀ a, ∃ b, p b = p a ∧ ∀ t, Commute b t := by
      intro a
      obtain ⟨b,hb,ht⟩ := hc a
      exact ⟨b,congrArg f hb,ht⟩
    apply centralStep crit p hp
    have hmem (b : N) : j b ∈ p.ker := congrArg Multiplicative.ofAdd
      ((he _).mpr ⟨b,rfl⟩ i (mem_insert_self i s))
    apply ih (j.codRestrict p.ker hmem) (q.comp p.ker.subtype)
      (fun a b e => hj (congrArg Subtype.val e))
    · intro a
      obtain ⟨b,hb,ht⟩ := hc a.val
      have hbk : b ∈ p.ker := (congrArg f hb).trans a.property
      exact ⟨⟨b,hbk⟩,hb,fun t => Subtype.ext (ht t.val).eq⟩
    · intro a
      constructor
      · intro ha
        obtain ⟨b,hb⟩ := (he a.val).mp (by
          intro k hk
          rcases mem_insert.mp hk with rfl|hk
          · exact congrArg Multiplicative.toAdd (show p a.val = 1 from a.property)
          · exact ha k hk)
        exact ⟨b,Subtype.ext hb⟩
      · rintro ⟨b,rfl⟩ k hk
        exact (he _).mpr ⟨b,rfl⟩ k (mem_insert_of_mem hk)
end ProductLemmas

def marks (a : Fin n → Arrow X d) : Finset X :=
  univ.image (fun i => (a i).x) ∪ univ.image (fun i => (a i).y)

abbrev Fixers (A : OrderAction U X) (D : AddSubgroup (Vec d)) (a : Fin n → Arrow X d) :=
  pointFix (arrows A d) (over A D) a

private theorem fixedMarks (A : OrderAction U X) (D : AddSubgroup (Vec d))
    (a : Fin n → Arrow X d) (g : Fixers A D a) (x : X) (hx : x ∈ marks a) :
    A.go g.val.1.right x = x := by
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact congrArg Arrow.x (g.property.2 i)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact congrArg Arrow.y (g.property.2 i)

private def readout (A : OrderAction U X) (D : AddSubgroup (Vec d))
    (a : Fin n → Arrow X d) :
    Fixers A D a →* Multiplicative ((↥(marks a) ⊕ Fin d) → ℤ) where
  toFun g := Multiplicative.ofAdd (Sum.elim (fun x => B g.val x.val) (Z g.val))
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    funext i
    cases i <;> rfl
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    funext i
    cases i with
    | inl x =>
      change B (g.val * h.val) x.val = B g.val x.val + B h.val x.val
      have e : (A.go g.val.1.right).symm x.val = x.val :=
        (A.go g.val.1.right).symm_apply_eq.mpr (fixedMarks A D a g x.val x.property).symm
      rw [B_mul,e]
    | inr j => rfl

private def includeMarked (A : OrderAction U X) (D : AddSubgroup (Vec d))
    (a : Fin n → Arrow X d) : marked A (marks a) →* Fixers A D a where
  toFun g := ⟨(g.val,1),D.zero_mem,fun i => by
    have hx := g.property (a i).x (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    have hy := g.property (a i).y (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    change shift A (g.val,1) (a i) = a i
    refine Arrow.ext rfl hx.1 hy.1 rfl ?_
    change (a i).k + (g.val.left.toAdd (A.go g.val.right (a i).x) -
      g.val.left.toAdd (A.go g.val.right (a i).y)) + pair _ 0 = (a i).k
    rw [hx.1,hy.1,hx.2,hy.2,pair_zero]
    omega⟩
  map_one' := rfl
  map_mul' _ _ := by apply Subtype.ext; exact Prod.ext rfl (one_mul _).symm

private theorem exact_marks (A : OrderAction U X) (D : AddSubgroup (Vec d))
    (a : Fin n → Arrow X d) (g : Fixers A D a) :
    readout A D a g = 1 ↔ ∃ b, includeMarked A D a b = g := by
  constructor
  · intro h
    have hb : ∀ x ∈ marks a, B g.val x = 0 :=
      fun x hx => congrFun (congrArg Multiplicative.toAdd h) (Sum.inl ⟨x,hx⟩)
    have hz : Z g.val = 0 :=
      funext (fun i => congrFun (congrArg Multiplicative.toAdd h) (Sum.inr i))
    exact ⟨⟨g.val.1,fun x hx => ⟨fixedMarks A D a g x hx,hb x hx⟩⟩,
      Subtype.ext (Prod.ext rfl (congrArg Multiplicative.ofAdd hz.symm))⟩
  · rintro ⟨b,rfl⟩
    apply congrArg Multiplicative.ofAdd
    funext i
    cases i with
    | inl x => exact (b.property _ x.property).2
    | inr j => rfl

private theorem central_readout (A : OrderAction U X) (D : AddSubgroup (Vec d))
    (a : Fin n → Arrow X d) (g : Fixers A D a) :
    ∃ b, readout A D a b = readout A D a g ∧ ∀ t, Commute b t := by
  let u := Finsupp.filter (fun x => x ∈ marks a) (B g.val)
  have hu (x : X) (h : x ∈ marks a) : u x = B g.val x :=
    Finsupp.filter_apply_pos _ _ h
  let b₀ : Actors A d := (⟨Multiplicative.ofAdd u,1⟩,g.val.2)
  have hb : b₀ ∈ Fixers A D a := by
    refine ⟨g.property.1,fun i => ?_⟩
    have hx : (a i).x ∈ marks a := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have hy : (a i).y ∈ marks a := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    change shift A b₀ (a i) = a i
    refine Arrow.ext rfl (A.unit _) (A.unit _) rfl ?_
    change (a i).k + (u (A.go 1 (a i).x) - u (A.go 1 (a i).y)) +
      pair (step (a i).c) (Z g.val) = _
    rw [A.unit,A.unit,hu _ hx,hu _ hy,← fixedMarks A D a g _ hx,← fixedMarks A D a g _ hy]
    exact congrArg Arrow.k (g.property.2 i)
  let b : Fixers A D a := ⟨b₀,hb⟩
  refine ⟨b,?_,?_⟩
  · apply congrArg Multiplicative.ofAdd
    funext i
    cases i with
    | inl x => exact hu x x.property
    | inr j => rfl
  · intro t
    have hf : gauges A t.val.1.right (Multiplicative.ofAdd u) = Multiplicative.ofAdd u := by
      apply congrArg Multiplicative.ofAdd
      apply Finsupp.ext
      intro x
      change Finsupp.domCongr (A.go t.val.1.right).toEquiv u x = u x
      rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
      let e := A.go t.val.1.right
      change u (e.symm x) = u x
      by_cases hx : x ∈ marks a
      · rw [e.symm_apply_eq.mpr (fixedMarks A D a t x hx).symm]
      · have hh : e.symm x ∉ marks a := by
          intro h
          have he : e (e.symm x) = e.symm x := fixedMarks A D a t _ h
          rw [e.apply_symm_apply] at he
          exact hx (he.symm ▸ h)
        exact (Finsupp.filter_apply_neg _ _ hh).trans (Finsupp.filter_apply_neg _ _ hx).symm
    apply Subtype.ext
    apply Prod.ext _ (mul_comm g.val.2 t.val.2)
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd u * gauges A 1 t.val.1.left =
        t.val.1.left * gauges A t.val.1.right (Multiplicative.ofAdd u)
      rw [hf,map_one]
      exact mul_comm _ _
    · exact (one_mul _).trans (mul_one _).symm

theorem stabilizers_from_criterion (A : OrderAction U X)
    (hm : ∀ s, AllF (marked A s)) (crit : ArtinCriterion)
    (D : AddSubgroup (Vec d)) (a : Fin n → Arrow X d) :
    AllF (Fixers A D a) := by
  apply manySteps crit (hm (marks a)) univ (includeMarked A D a) (readout A D a)
    (fun _ _ e => Subtype.ext (congrArg (fun g : Fixers A D a => g.val.1) e))
    (central_readout A D a)
  intro g
  rw [←exact_marks]
  simp only [mem_univ,forall_const]
  constructor
  · intro he
    exact congrArg Multiplicative.ofAdd (funext he : (readout A D a g).toAdd = (0 : (↥(marks a) ⊕ Fin d) → ℤ))
  · intro he
    rw [he]
    intro i
    rfl

theorem kernel_threshold [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hm : ∀ s, AllF (marked A s))
    (crit : ArtinCriterion)
    (hd : 0 < d) {v : Vec d} (hv : Primitive v) (m : ℕ) :
    TypeF (character A v).ker m ↔ m < weight v := by
  have hf : ∀ k, ∀ a : Fin k → Arrow X d, AllF (pointFix (arrows A d) (coord A v).ker a) := by
    rw [coord_kernel]
    exact fun _ a => stabilizers_from_criterion A hm crit (perp v) a
  exact (crit _ _ _ _ hf m).trans (by
    rw [coord_kernel,action_test A hd]
    exact primitive_threshold hp hv m)

theorem ambient_all [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hm : ∀ s, AllF (marked A s))
    (crit : ArtinCriterion) (hd : 0 < d) :
    AllF (Ambient A d) := by
  intro m
  let f : Actors A d →* Multiplicative ℤ := 1
  have he : f.ker = over A ⊤ := by ext;exact iff_of_true rfl trivial
  have hf : ∀ k, ∀ a : Fin k → Arrow X d, AllF (pointFix (arrows A d) f.ker a) := by
    rw [he]
    exact fun _ a => stabilizers_from_criterion A hm crit ⊤ a
  have ht : OrbitTest (arrows A d) f.ker m := by
    rw [he,action_test A hd]
    exact all_translations hp d m
  have h := (crit _ _ _ _ hf m).mpr ht
  have he' : (f.comp (SemidirectProduct.rightHom : Ambient A d →* Actors A d)).ker = ⊤ := by
    ext
    exact iff_of_true rfl trivial
  rw [he'] at h
  exact typeF_equiv Subgroup.topEquiv h

/-- This implication is conditional on two external theorems. -/
theorem reduction (seed : OrderedSeed)
    (crit : ArtinCriterion) : SingleGroup := by
  obtain ⟨X,U,lo,inf,gu,A,hp,hm⟩ := seed
  refine ⟨Ambient A 2,inferInstance,ambient_all A hp hm crit (by decide),fun n => ?_⟩
  have h : Primitive (slope n) := ⟨step (1,false),by rw [basis_pair];simp [slope]⟩
  have ht := kernel_threshold A hp hm crit (by decide : 0 < 2) h
  have hw : weight (slope n) = n+1 := by simp [weight,Fin.sum_univ_two,slope]
  exact ⟨character A (slope n),character_onto A h,(ht n).mpr (by omega),
    fun h' => (by have := (ht _).mp h';omega)⟩

/-- Restrict an epimorphism to the preimage of the multiples of n+2 and
divide by n+2. The old and new kernels are isomorphic. -/
theorem finite_cover {G : Type} [Group G] (χ : G →* Multiplicative ℤ)
    (hχ : Surjective χ) (n : ℕ) :
    ∃ H : Subgroup G, H.index = n+2 ∧ H ≠ ⊤ ∧
      ∃ f : H →* Multiplicative ℤ, Surjective f ∧ Nonempty (f.ker ≃* χ.ker) := by
  let k : ℤ := ↑(n+2 : ℕ)
  have hk : k ≠ 0 := by unfold k;omega
  let H := (AddSubgroup.zmultiples k).toSubgroup.comap χ
  have hi : H.index = n+2 := by
    unfold H
    rw [Subgroup.index_comap_of_surjective _ hχ,
      AddSubgroup.index_toSubgroup,Int.index_zmultiples]
    exact Int.natAbs_natCast _
  refine ⟨H,hi,fun h => by rw [h,Subgroup.index_top] at hi;omega,?_⟩
  have div (x : H) : (χ x.val).toAdd / k * k = (χ x.val).toAdd := by
    obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show (χ x.val).toAdd ∈ AddSubgroup.zmultiples k from x.property)
    rw [zsmul_eq_mul,Int.cast_id] at ha
    exact Int.ediv_mul_cancel ⟨a,ha.symm.trans (mul_comm a k)⟩
  let f : H →* Multiplicative ℤ := MonoidHom.mk'
    (fun x => Multiplicative.ofAdd ((χ x.val).toAdd / k)) (by
      intro x y
      apply Multiplicative.toAdd.injective
      change (χ (x*y).val).toAdd / k = (χ x.val).toAdd / k + (χ y.val).toAdd / k
      apply mul_right_cancel₀ hk
      rw [div,add_mul,div,div,Subgroup.coe_mul,map_mul]
      rfl)
  refine ⟨f,?_,?_⟩
  · intro a
    obtain ⟨x,hx⟩ := hχ (Multiplicative.ofAdd (a.toAdd*k))
    have hm : x ∈ H := by
      change (χ x).toAdd ∈ AddSubgroup.zmultiples k
      rw [hx]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨a.toAdd,by simp⟩
    exact ⟨⟨x,hm⟩,Multiplicative.toAdd.injective (by
      change (χ x).toAdd / k = a.toAdd
      rw [hx]
      exact (Int.eq_ediv_of_mul_eq_left hk rfl).symm)⟩
  · have hle : χ.ker ≤ H := by
      intro x hx
      change χ x ∈ (AddSubgroup.zmultiples k).toSubgroup
      rw [show χ x = 1 from hx]
      exact Subgroup.one_mem _
    have he : f.ker = χ.ker.subgroupOf H := by
      ext x
      change (Multiplicative.ofAdd ((χ x.val).toAdd / k) = 1) ↔ (χ x.val = 1)
      constructor
      · intro h
        have hz : (χ x.val).toAdd / k = 0 := congrArg Multiplicative.toAdd h
        have hc := div x
        rw [hz,zero_mul] at hc
        exact congrArg Multiplicative.ofAdd hc.symm
      · intro h
        rw [h]
        exact congrArg Multiplicative.ofAdd (Int.zero_ediv _)
    rw [he]
    exact ⟨Subgroup.subgroupOfEquivOfLe hle⟩

/-- The proper, pairwise distinct finite-index formulation of Problem 21.119. -/
def ProperFamily : Prop :=
  ∃ (G : Type) (_ : Group G), AllF G ∧ ∃ H : ℕ → Subgroup G, Injective H ∧
    ∀ n, (H n).index = n+2 ∧ H n ≠ ⊤ ∧ ∃ f : H n →* Multiplicative ℤ,
      Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1)

theorem proper_of_single (hs : SingleGroup) : ProperFamily := by
  obtain ⟨G,gr,hg,h⟩ := hs
  have h' : ∀ n : ℕ, ∃ H : Subgroup G, H.index = n+2 ∧ H ≠ ⊤ ∧
      ∃ f : H →* Multiplicative ℤ, Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1) := by
    intro n
    obtain ⟨χ,hχ,h1,h2⟩ := h n
    obtain ⟨H,hi,ht,f,hf,⟨e⟩⟩ := finite_cover χ hχ n
    exact ⟨H,hi,ht,f,hf,typeF_equiv e.symm h1,fun h3 => h2 (typeF_equiv e h3)⟩
  choose H hH using h'
  refine ⟨G,gr,hg,H,?_,hH⟩
  intro i j he
  have hi := (hH i).1
  rw [he,(hH j).1] at hi
  omega

theorem proper_reduction (seed : OrderedSeed) (crit : ArtinCriterion) : ProperFamily :=
  proper_of_single (reduction seed crit)

/-- A nonzero integral covector is an integral multiple of a primitive one. -/
private theorem normalizeVector (v : Vec d) (hv : v ≠ 0) :
    ∃ (w : Vec d) (k : ℤ), Primitive w ∧ v = k • w ∧ weight w ≤ weight v := by
  let f : Vec d →+ ℤ := AddMonoidHom.mk' (pair v) (by
    intro a b; simp [pair,mul_add,sum_add_distrib])
  obtain ⟨u,hu⟩ := IsAddCyclic.exists_generator (α:=f.range)
  obtain ⟨z,hz⟩ := u.property
  let k := u.val
  have he : ∀ i, ∃ b : ℤ, k * b = v i := by
    intro i
    obtain ⟨b,hb⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (hu ⟨v i,step (i,false),basis_pair _ _⟩)
    have hb' : b • k = v i := congrArg Subtype.val hb
    exact ⟨b,by simpa only [zsmul_eq_mul,Int.cast_id,mul_comm b] using hb'⟩
  choose w hw using he
  have hvw : v = k • w := funext (fun i => by simpa [Pi.smul_apply] using (hw i).symm)
  have hk : k ≠ 0 := fun h => hv (by rw [hvw,h,zero_smul])
  refine ⟨w,k,⟨z,?_⟩,hvw,?_⟩
  · apply mul_left_cancel₀ hk
    rw [mul_one]
    calc
      _ = pair v z := by simp only [pair,mul_sum,← mul_assoc,hw]
      _ = k := hz
  · rw [hvw,weight_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hk)

/-- Equality to the positive ray through an integral vector. -/
def OnRay (w : Fin d → ℝ) (v : Vec d) :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, w i = t * (v i : ℝ)

private theorem primitive_rays (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    (∀ v : Vec d, v ≠ 0 → weight v ≤ m → ¬ OnLine w v) ↔
    ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by
  constructor
  · rintro h v ⟨z,hz⟩ hm ⟨t,_,ht⟩
    exact h v (by rintro rfl;simp [pair] at hz) hm ⟨t,ht⟩
  · rintro h v hv hm hl
    obtain ⟨p,k,hp,he,hle⟩ := normalizeVector v hv
    obtain ⟨t,ht⟩ := hl
    have ht' : ∀ i, w i = (t * (k : ℝ)) * (p i : ℝ) := by
      intro i
      rw [ht,he]
      simp [Pi.smul_apply,mul_assoc]
    rcases lt_trichotomy (t * (k : ℝ)) 0 with hn|hz|hp'
    · have hneg : Primitive (-p) := by
        obtain ⟨x,hx⟩ := hp
        exact ⟨-x,by simpa [pair] using hx⟩
      refine h (-p) hneg (by simpa [weight] using hle.trans hm) ⟨_,neg_pos.mpr hn,?_⟩
      intro i
      simpa using ht' i
    · apply hw
      exact funext fun i => by rw [ht',hz,zero_mul];rfl
    · exact h p hp (hle.trans hm) ⟨_,hp',ht'⟩

/-- Nonvanishing on the actual pointwise stabilizer of each ordered clique.
The acting group includes finitely supported endpoint gauges. -/
def Nonvanishing (A : OrderAction U X) (w : Fin d → ℝ) (m : ℕ) : Prop :=
  ∀ n ≤ m, ∀ a : Cliques (arrows A d) n, ∃ g ∈ pointFix (arrows A d) ⊤ a.val,
    evalR w (Z g) ≠ 0

private theorem actual_projection (A : OrderAction U X) (a : Config X d n) (z : Vec d) :
    Liftable a.1 z ↔ ∃ g ∈ pointFix (arrows A d) ⊤ (listClique A a).val, Z g = z := by
  constructor
  · rintro ⟨u,hu⟩
    let g : Actors A d := (⟨Multiplicative.ofAdd u,1⟩, Multiplicative.ofAdd z)
    refine ⟨g,⟨trivial,?_⟩,rfl⟩
    intro i
    refine Arrow.ext rfl (A.unit _) (A.unit _) rfl ?_
    change a.2 i + (u (A.go 1 (a.1.x i)) - u (A.go 1 (a.1.y i))) +
      pair (step (a.1.c i)) z = a.2 i
    rw [A.unit,A.unit,add_assoc,hu,add_zero]
  · rintro ⟨g,⟨_,hf⟩,rfl⟩
    refine ⟨B g,fun i => ?_⟩
    have hx : A.go g.1.right (a.1.x i) = a.1.x i := congrArg Arrow.x (hf i)
    have hy : A.go g.1.right (a.1.y i) = a.1.y i := congrArg Arrow.y (hf i)
    have hk : a.2 i + (B g (A.go g.1.right (a.1.x i)) - B g (A.go g.1.right (a.1.y i))) +
        pair (step (a.1.c i)) (Z g) = a.2 i := congrArg Arrow.k (hf i)
    rw [hx,hy,add_assoc] at hk
    exact add_left_cancel (hk.trans (add_zero _).symm)

theorem stabilizer_rays [Infinite X] (A : OrderAction U X)
    (hd : 0 < d) (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    Nonvanishing A w m ↔ ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by
  rw [← primitive_rays w hw m,← visible_iff (X:=X) w hw m]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    refine ⟨⟨step (i,false),by rw [evalBasis];exact hi⟩,?_⟩
    intro n hn p
    obtain ⟨g,hg,he⟩ := h n hn (listClique A (p,0))
    exact ⟨Z g,(actual_projection A (p,0) _).mpr ⟨g,hg,rfl⟩,he⟩
  · intro h n hn a
    obtain ⟨b,rfl⟩ := list_surj A hd a
    obtain ⟨z,hz,hne⟩ := h.2 n hn b.1
    obtain ⟨g,hg,rfl⟩ := (actual_projection A b z).mp hz
    exact ⟨g,hg,hne⟩

/-- A concrete action over the rationals realizes the whole orbit spectrum.
No group finiteness assertion about the full order automorphism group is used. -/
theorem rational_action :
    ∃ (U : Type) (_ : Group U) (A : OrderAction U ℚ), Oligo (Set.range A.go) ∧
      ∀ n : ℕ, Surjective (character A (slope n)) ∧
      ∀ m, OrbitTest (arrows A 2) (coord A (slope n)).ker m ↔ m ≤ n := by
  let : Group (ℚ ≃o ℚ) := {
    mul := fun e f => f.trans e
    one := OrderIso.refl ℚ
    inv := OrderIso.symm
    mul_assoc := fun _ _ _ => rfl
    one_mul := fun _ => rfl
    mul_one := fun _ => rfl
    inv_mul_cancel := fun f => OrderIso.ext (funext fun a => f.symm_apply_apply a) }
  let A : OrderAction (ℚ ≃o ℚ) ℚ := ⟨id,fun _ => rfl,fun _ _ _ => rfl⟩
  have h : Oligo (Set.range A.go) := by
    rw [show Set.range A.go = Set.univ from Set.range_id]
    exact full_order_oligo
  exact ⟨_,inferInstance,A,h,epimorphism_and_orbits A h⟩

/-- The pointwise stabilizer of a finite set of endpoints in the original order action. -/
def keep (A : OrderAction U X) (s : Finset X) : Subgroup U where
  carrier := {g | ∀ x ∈ s, A.go g x = x}
  one_mem' x _ := A.unit x
  mul_mem' {g h} hg hh x hx := by rw [A.comp,hh x hx,hg x hx]
  inv_mem' {g} hg x hx := by
    calc
      _ = A.go g⁻¹ (A.go g x) := congrArg _ (hg x hx).symm
      _ = _ := by rw [← A.comp,inv_mul_cancel,A.unit]

/-- An infinite ordered action with finitely many tuple orbits in every arity
and type F-infinity pointwise stabilizers of all finite sets, including the empty set. -/
def OrderInput : Prop :=
  ∃ (X U : Type) (_ : LinearOrder X) (_ : Infinite X) (_ : Group U)
    (A : OrderAction U X), Oligo (Set.range A.go) ∧ ∀ s : Finset X, AllF (keep A s)

section Lamps
variable (A : OrderAction U X) (s : Finset X)
private abbrev Outside (s : Finset X) := {x : X // x ∉ s}

private def lampGraph : GraphAction (keep A s) (Outside s) where
  edge x y := x ≠ y
  sym _ _ := Ne.symm
  irr _ h := h rfl
  act g x := ⟨A.go g.val x.val,fun hx => x.property (by
    have he : A.go g.val x.val = x.val := (A.go g.val).injective (g.property _ hx)
    rwa [he] at hx)⟩
  one x := Subtype.ext (A.unit _)
  mul g h x := Subtype.ext (A.comp _ _ _)
  preserve g _ _ h e := h (Subtype.ext ((A.go g.val).injective (congrArg Subtype.val e)))

private theorem lampOrbits (hp : Oligo (Set.range A.go)) (m : ℕ) :
    OrbitTest (lampGraph A s) (1 : keep A s →* Multiplicative ℤ).ker m := by
  intro n _
  obtain ⟨k,c,hc⟩ := hp (s.card+n)
  let f : Fin s.card → X := fun i => (s.equivFin.symm i).val
  let e (a : Cliques (lampGraph A s) n) := Fin.append f (fun i => (a.val i).val)
  refine ⟨k,fun a => c (e a,e a),fun a b hab => ?_⟩
  obtain ⟨g,⟨u,rfl⟩,he,_⟩ := hc (e a,e a) (e b,e b) hab
  have hu : u ∈ keep A s := by
    intro x hx
    have h := he (Fin.castAdd n (s.equivFin ⟨x,hx⟩))
    simpa [e,f] using h
  refine ⟨⟨u,hu⟩,rfl,fun i => Subtype.ext ?_⟩
  change A.go u (a.val i).val = (b.val i).val
  simpa [e] using he (Fin.natAdd s.card i)

private theorem lampStabs (hf : ∀ t, AllF (keep A t)) (n : ℕ) (a : Fin n → Outside s) :
    AllF (pointFix (lampGraph A s) (1 : keep A s →* Multiplicative ℤ).ker a) := by
  let t := s ∪ univ.image (fun i => (a i).val)
  have hle : keep A t ≤ keep A s := fun _ hg x hx => hg x (mem_union_left _ hx)
  have he : pointFix (lampGraph A s) (1 : keep A s →* Multiplicative ℤ).ker a =
      (keep A t).subgroupOf (keep A s) := by
    ext g
    constructor
    · rintro ⟨_,h⟩ x hx
      rcases mem_union.mp hx with hx|hx
      · exact g.property x hx
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact congrArg Subtype.val (h i)
    · intro h
      change g.val ∈ keep A t at h
      exact ⟨rfl,fun i => Subtype.ext (h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))⟩
  rw [he]
  exact fun m => typeF_equiv (Subgroup.subgroupOfEquivOfLe hle).symm (hf t m)

private theorem lampComm (g h : RAAG (lampGraph A s)) : g * h = h * g := by
  let L := lampGraph A s
  have hh (x : Outside s) : letter L x ∈ Subgroup.center (RAAG L) := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply (Subgroup.mem_centralizer_singleton_iff.mp
      (PresentedGroup.generated_by (relations L) (Subgroup.centralizer {letter L x}) ?_ a)).eq
    intro y
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    by_cases he : y = x
    · subst y;exact Commute.refl _
    have hxy := mul_inv_eq_one.mp (commute_letter L (a:=y) (b:=x) he)
    exact mul_inv_eq_iff_eq_mul.mp hxy
  exact Subgroup.mem_center_iff.mp (PresentedGroup.generated_by (relations L) _ hh h) g

private def lampMap : RAAG (lampGraph A s) →* Multiplicative (X →₀ ℤ) :=
  PresentedGroup.toGroup (f:=fun x : Outside s => Multiplicative.ofAdd (Finsupp.single x.val (1 : ℤ))) (by
    rintro _ ⟨a,b,_,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    rw [mul_comm (Multiplicative.ofAdd (Finsupp.single a.val (1 : ℤ))) _,mul_inv_cancel_right,
      mul_inv_cancel])

private theorem lampLetter (x : Outside s) :
    lampMap A s (letter (lampGraph A s) x) = Multiplicative.ofAdd (Finsupp.single x.val 1) :=
  PresentedGroup.toGroup.of _

private theorem lampInjective : Injective (lampMap A s) := by
  let L := lampGraph A s
  let : CommGroup (RAAG L) := { (inferInstance : Group (RAAG L)) with mul_comm := lampComm A s }
  let F (x : X) : ℤ →+ Additive (RAAG L) := if h : x ∉ s then
    AddMonoidHom.mk' (fun a : ℤ => Additive.ofMul (letter L ⟨x,h⟩ ^ a))
      (fun a b => congrArg Additive.ofMul (zpow_add _ a b)) else 0
  let f := AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom F)
  have he : f.comp (lampMap A s) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    change f (lampMap A s (letter (lampGraph A s) x)) = letter L x
    rw [lampLetter]
    change ((Finsupp.liftAddHom F) (Finsupp.single x.val 1)).toMul = _
    rw [Finsupp.liftAddHom_apply_single]
    unfold F
    rw [dite_eq_left x.property]
    exact zpow_one (letter L x)
  exact LeftInverse.injective (g:=f) (fun g => DFunLike.congr_fun he g)

private theorem lampRange (u : X →₀ ℤ) :
    (∀ x ∈ s, u x = 0) ↔ ∃ a, lampMap A s a = Multiplicative.ofAdd u := by
  let L := lampGraph A s
  constructor
  · induction u using Finsupp.induction with
    | zero => exact fun _ => ⟨1,map_one _⟩
    | single_add x b v hx hb ih =>
      intro he
      have hxs : x ∉ s := by
        intro h
        have hh := he x h
        rw [add_apply,Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp hx,add_zero] at hh
        exact hb hh
      obtain ⟨a,ha⟩ := ih (by
        intro y hy
        have hh := he y hy
        have ne : y ≠ x := fun e => hxs (e ▸ hy)
        rwa [add_apply,Finsupp.single_eq_of_ne ne,zero_add] at hh)
      refine ⟨letter L ⟨x,hxs⟩ ^ b * a,?_⟩
      rw [map_mul,map_zpow,ha,lampLetter]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul,toAdd_zpow]
      change b • Finsupp.single x (1 : ℤ) + v = Finsupp.single x b + v
      congr 1
      ext y
      simp only [smul_apply, Finsupp.single_apply]
      split <;> simp
  · rintro ⟨a,ha⟩ x hx
    let f : Multiplicative (X →₀ ℤ) →* Multiplicative ℤ :=
      MonoidHom.mk' (fun v => Multiplicative.ofAdd (v.toAdd x)) (fun _ _ => rfl)
    have he : f.comp (lampMap A s) = 1 := by
      apply PresentedGroup.ext
      intro y
      change f (lampMap A s (letter L y)) = 1
      rw [lampLetter]
      exact congrArg Multiplicative.ofAdd
        (Finsupp.single_eq_of_ne (a:=y.val) (a':=x) (b:=(1:ℤ)) (fun e => y.property (e ▸ hx)))
    have he' : f (lampMap A s a) = 1 := DFunLike.congr_fun he a
    rw [ha] at he'
    exact congrArg Multiplicative.toAdd he'

private theorem lampTransport (g : keep A s) (a : RAAG (lampGraph A s)) :
    lampMap A s (artinAction (lampGraph A s) g a) = gauges A g.val (lampMap A s a) := by
  let L := lampGraph A s
  have e : (lampMap A s).comp (permute L g) = (gauges A g.val).toMonoidHom.comp (lampMap A s) := by
    apply PresentedGroup.ext
    intro x
    change lampMap A s (permute L g (letter L x)) = gauges A g.val (lampMap A s (letter L x))
    rw [perm_letter,lampLetter,lampLetter]
    apply congrArg Multiplicative.ofAdd
    change Finsupp.single (A.go g.val x.val) 1 =
      Finsupp.domCongr (A.go g.val).toEquiv (Finsupp.single x.val 1)
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
    rfl
  exact DFunLike.congr_fun e a

private def lampEmbedding : ProductGroup (lampGraph A s) →* marked A s where
  toFun g := ⟨⟨lampMap A s g.left,g.right.val⟩,fun x hx =>
      ⟨g.right.property x hx,(lampRange A s _).mpr ⟨g.left,rfl⟩ x hx⟩⟩
  map_one' := Subtype.ext (SemidirectProduct.ext (map_one (lampMap A s)) rfl)
  map_mul' g h := by
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    change lampMap A s (g.left * artinAction (lampGraph A s) g.right h.left) =
      lampMap A s g.left * gauges A g.right.val (lampMap A s h.left)
    rw [map_mul,lampTransport]

private def lampEquiv : ProductGroup (lampGraph A s) ≃* marked A s :=
  MulEquiv.ofBijective (lampEmbedding A s) (by
    constructor
    · intro g h he
      apply SemidirectProduct.ext
      · exact lampInjective A s (congrArg (fun b : marked A s => b.val.left) he)
      · exact Subtype.ext (congrArg (fun b : marked A s => b.val.right) he)
    · intro k
      obtain ⟨a,ha⟩ := (lampRange A s k.val.left.toAdd).mp (fun x hx => (k.property x hx).2)
      exact ⟨⟨a,⟨k.val.right,fun x hx => (k.property x hx).1⟩⟩,
        Subtype.ext (SemidirectProduct.ext ha rfl)⟩)

theorem marked_all (hp : Oligo (Set.range A.go)) (hf : ∀ t, AllF (keep A t))
    (crit : ArtinCriterion) : AllF (marked A s) := by
  let L := lampGraph A s
  let f : keep A s →* Multiplicative ℤ := 1
  intro m
  have h := (crit _ _ L f (lampStabs A s hf) m).mpr (lampOrbits A s hp m)
  have he : (f.comp (SemidirectProduct.rightHom : ProductGroup L →* keep A s)).ker = ⊤ := by
    ext;exact iff_of_true rfl trivial
  rw [he] at h
  exact typeF_equiv (Subgroup.topEquiv.trans (lampEquiv A s)) h
end Lamps

theorem ordered_seed (input : OrderInput) (crit : ArtinCriterion) : OrderedSeed := by
  obtain ⟨X,U,lo,inf,gr,A,hp,hf⟩ := input
  exact ⟨X,U,lo,inf,gr,A,hp,fun s => marked_all A s hp hf crit⟩

/-- The cyclic vertex case of the graph-wreath finiteness criterion, with
a strong stabilizer assumption in every arity. The acting group is unrestricted. -/
def GraphWreathInput : Prop :=
  ∀ (H V : Type) [Group H] (L : GraphAction H V),
    (∀ n, ∀ a : Fin n → V, AllF (pointFix L ⊤ a)) →
    ∀ m, TypeF (ProductGroup L) m ↔ OrbitTest L ⊤ m

/-- The subgroup of the Artin semidirect product lying over K. -/
def preimageGroup (L : GraphAction H V) (K : Subgroup H) : Subgroup (ProductGroup L) :=
  K.comap SemidirectProduct.rightHom

section Restrict
variable (L : GraphAction H V) (K : Subgroup H)
private def onSubgroup : GraphAction K V where
  edge := L.edge
  sym := L.sym
  irr := L.irr
  act g := L.act g.val
  one := L.one
  mul g h := L.mul g.val h.val
  preserve g := L.preserve g.val

private def restrictEquiv : ProductGroup (onSubgroup L K) ≃* preimageGroup L K where
  toFun g := ⟨⟨g.left,g.right.val⟩,g.right.property⟩
  invFun g := ⟨g.val.left,⟨g.val.right,g.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem restrictStab (a : Fin n → V) :
    Nonempty (pointFix (onSubgroup L K) ⊤ a ≃* pointFix L K a) := by
  have hle : pointFix L K a ≤ K := fun _ hg => hg.1
  have he : pointFix (onSubgroup L K) ⊤ a = (pointFix L K a).subgroupOf K := by
    ext g
    exact ⟨fun h => ⟨g.property,h.2⟩,fun h => ⟨trivial,h.2⟩⟩
  rw [he]
  exact ⟨Subgroup.subgroupOfEquivOfLe hle⟩

private theorem restrictOrbits (m : ℕ) :
    OrbitTest (onSubgroup L K) ⊤ m ↔ OrbitTest L K m := by
  have e (n : ℕ) : Related (n:=n) (onSubgroup L K) ⊤ = Related (n:=n) L K := by
    funext a b
    exact propext ⟨fun ⟨g,_,hg⟩ => ⟨g.val,g.property,hg⟩,
      fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩,trivial,h⟩⟩
  exact forall_congr' fun n => forall_congr' fun _ => by
    rw [e]
    rfl

theorem restricted_criterion (km : GraphWreathInput)
    (hf : ∀ n, ∀ a : Fin n → V, AllF (pointFix L K a)) (m : ℕ) :
    TypeF (preimageGroup L K) m ↔ OrbitTest L K m := by
  have ht : ∀ n, ∀ a : Fin n → V, AllF (pointFix (onSubgroup L K) ⊤ a) := by
    intro n a r
    obtain ⟨e⟩ := restrictStab L K a
    exact typeF_equiv e.symm (hf n a r)
  rw [← restrictOrbits,← km _ _ _ ht]
  exact ⟨typeF_equiv (restrictEquiv L K).symm,typeF_equiv (restrictEquiv L K)⟩
end Restrict

theorem artin_criterion (km : GraphWreathInput) : ArtinCriterion := by
  intro H V gr L χ hf m
  exact restricted_criterion L χ.ker km hf m

theorem lattice_threshold [Infinite X] (A : OrderAction U X) (hd : 0 < d)
    (hp : Oligo (Set.range A.go)) (hf : ∀ s, AllF (keep A s))
    (km : GraphWreathInput) (D : AddSubgroup (Vec d)) (m : ℕ) :
    TypeF (preimageGroup (arrows A d) (over A D)) m ↔ Avoids D m := by
  have crit := artin_criterion km
  have hm := fun s => marked_all A s hp hf crit
  exact (restricted_criterion _ _ km
    (fun _ a => stabilizers_from_criterion A hm crit D a) m).trans
    (graph_threshold A hp hd D m)

/-- On the affine chart of positive rays represented by (x,1), collect
the slopes passing the pointwise stabilizer test through degree m. -/
def Chart (A : OrderAction U X) (m : ℕ) : Set ℝ :=
  {x | Nonvanishing A (fun i : Fin 2 => if i = 0 then x else 1) m}

section Slopes
variable [Infinite X] (A : OrderAction U X)

theorem chart_formula (x : ℝ) (m : ℕ) :
    x ∈ Chart A m ↔ ∀ a b : ℤ, b ≠ 0 → a.natAbs + b.natAbs ≤ m → x ≠ a / b := by
  let f : Fin 2 → ℝ := fun i => if i = 0 then x else 1
  have hf : f ≠ 0 := fun h => by have hh := congrFun h 1;simp [f] at hh
  change Nonvanishing A f m ↔ _
  rw [stabilizer_rays A (by decide : 0 < 2) f hf,← primitive_rays f hf]
  constructor
  · intro h a b hb hm he
    let v : Vec 2 := fun i => if i = 0 then a else b
    have hv : v ≠ 0 := fun h' => hb (by simpa [v] using congrFun h' 1)
    refine h v hv (by simpa [weight,v,Fin.sum_univ_two] using hm) ⟨(b : ℝ)⁻¹,?_⟩
    intro i
    by_cases hi : i = 0
    · simp [f,v,hi,he,div_eq_mul_inv,mul_comm]
    · simp [f,v,hi,hb]
  · rintro h v _ hm ⟨t,ht⟩
    have h0 : x = t * (v 0 : ℝ) := by simpa [f] using ht 0
    have h1 : 1 = t * (v 1 : ℝ) := by simpa [f] using ht 1
    have hne : v 1 ≠ 0 := fun e => by simp [e] at h1
    apply h (v 0) (v 1) hne (by simpa [weight,Fin.sum_univ_two] using hm)
    rw [eq_div_iff (Int.cast_ne_zero.mpr hne),h0,mul_right_comm,←h1,one_mul]

theorem chart_strict (m : ℕ) : Chart A (m+1) ⊂ Chart A m := by
  refine ⟨fun x hx => ?_,fun h => ?_⟩
  · rw [chart_formula] at hx ⊢
    exact fun a b hb ht => hx a b hb (by omega)
  · have he : (m : ℝ) ∈ Chart A m := by
      rw [chart_formula]
      intro a b hb ht hv
      have he : (m : ℤ) * b = a := by
        rw [eq_div_iff (Int.cast_ne_zero.mpr hb)] at hv
        exact_mod_cast hv
      rw [←he,Int.natAbs_mul,Int.natAbs_natCast] at ht
      have pos := Int.natAbs_pos.mpr hb
      have := Nat.le_mul_of_pos_right m pos
      omega
    exact (chart_formula A _ _).mp (h he) (m : ℤ) 1 one_ne_zero (by simp) (by simp)

theorem chart_limit :
    (⋂ m : ℕ, Chart A m) = {x | Irrational x} ∧
    Dense (⋂ m : ℕ, Chart A m) ∧ interior (⋂ m : ℕ, Chart A m) = ∅ ∧
    ¬ IsOpen (⋂ m : ℕ, Chart A m) := by
  have he : (⋂ m : ℕ, Chart A m) = {x | Irrational x} := by
    ext x
    change _ ↔ Irrational x
    rw [Set.mem_iInter,irrational_iff_ne_rational]
    exact ⟨fun h a b hb => (chart_formula A x _).mp (h _) a b hb le_rfl,
      fun h m => (chart_formula A x m).mpr fun a b hb _ => h a b hb⟩
  rw [he]
  have hd : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
  have hi : interior {x : ℝ | Irrational x} = ∅ := hd.interior_compl
  refine ⟨rfl,dense_irrational,hi,fun ho => ?_⟩
  rw [ho.interior_eq] at hi
  exact (Set.ne_empty_iff_nonempty.mpr ⟨_,irrational_sqrt_two⟩) hi
end Slopes

/-- Conditional solution of the single-group and proper finite-index formulations.
The two inputs are the existence of an ordered action with type F-infinity
point stabilizers in all arities and the cyclic graph-wreath criterion. -/
theorem schesler_reduction (input : OrderInput) (km : GraphWreathInput) :
    SingleGroup ∧ ProperFamily := by
  have crit := artin_criterion km
  have h := reduction (ordered_seed input crit) crit
  exact ⟨h,proper_of_single h⟩

namespace DyadicAction

/-- The subring of dyadic rationals. -/
abbrev D := ↥(Subring.closure ({(1/2 : ℚ)} : Set ℚ))
abbrev Points := Set.Ioo (0:D) 1

instance plGroup : Group (D ≃o D) where
  mul e f := f.trans e
  one := OrderIso.refl D
  inv := OrderIso.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := OrderIso.ext (funext fun a => f.symm_apply_apply a)

/-- A finite subdivision suffices, and slopes on its pieces are powers of two. -/
def PL (g : D ≃o D) : Prop :=
  ∃ s : Finset D, ∀ x y : D, x < y → (∀ t ∈ s, ¬ (x < t ∧ t < y)) →
    ∃ k : ℤ, ∀ z : D, x ≤ z → z ≤ y →
      (g z : ℚ) - (g x : ℚ) = (2:ℚ)^k * ((z:ℚ)-(x:ℚ))

def Supported (g : D ≃o D) (a b : D) : Prop :=
  ∀ x : D, x ≤ a ∨ b ≤ x → g x = x

theorem pl_one : PL 1 := by
  refine ⟨∅, fun x y _ _ => ⟨0, fun z _ _ => ?_⟩⟩
  change (z:ℚ) - (x:ℚ) = (2:ℚ)^(0:ℤ) * _
  rw [zpow_zero, one_mul]

theorem pl_mul {g h : D ≃o D} : PL g → PL h → PL (g*h) := by
  rintro ⟨s,hs⟩ ⟨t,ht⟩
  refine ⟨t ∪ s.image h.symm, fun x y hxy hfree => ?_⟩
  obtain ⟨a,ha⟩ := ht x y hxy (fun z hz => hfree z (mem_union_left _ hz))
  obtain ⟨b,hb⟩ := hs (h x) (h y) (h.strictMono hxy) (by
    intro z hz hh
    apply hfree (h.symm z) (mem_union_right _ (mem_image_of_mem h.symm hz))
    exact ⟨(h.lt_symm_apply).mpr hh.1,(h.symm_apply_lt).mpr hh.2⟩)
  refine ⟨b+a, fun z hxz hzy => ?_⟩
  change (g (h z) : ℚ) - (g (h x) : ℚ) = _
  rw [hb _ (h.monotone hxz) (h.monotone hzy), ha _ hxz hzy,
    zpow_add₀ (by norm_num : (2:ℚ) ≠ 0), mul_assoc]

theorem pl_inv {g : D ≃o D} : PL g → PL g⁻¹ := by
  rintro ⟨s,hs⟩
  refine ⟨s.image g, fun x y hxy hfree => ?_⟩
  obtain ⟨a,ha⟩ := hs (g.symm x) (g.symm y) (g.symm.strictMono hxy) (by
    intro z hz hh
    apply hfree (g z) (mem_image_of_mem g hz)
    exact ⟨(g.symm_apply_lt).mp hh.1,(g.lt_symm_apply).mp hh.2⟩)
  refine ⟨-a, fun z hxz hzy => ?_⟩
  change (g.symm z : ℚ) - (g.symm x : ℚ) = _
  have he := ha _ (g.symm.monotone hxz) (g.symm.monotone hzy)
  rw [g.apply_symm_apply, g.apply_symm_apply] at he
  rw [he, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))]

/-- Thompson's interval group, extended by the identity outside the unit interval. -/
def F : Subgroup (D ≃o D) where
  carrier := {g | PL g ∧ Supported g 0 1}
  one_mem' := ⟨pl_one, fun _ _ => rfl⟩
  mul_mem' {g h} hg hh := ⟨pl_mul hg.1 hh.1, by
    intro x hx
    change g (h x) = x
    rw [hh.2 x hx,hg.2 x hx]⟩
  inv_mem' {g} hg := ⟨pl_inv hg.1, by
    intro x hx
    change g.symm x = x
    exact g.injective ((g.apply_symm_apply x).trans (hg.2 x hx).symm)⟩

theorem fixes_zero (g : F) : g.val 0 = 0 := g.property.2 0 (.inl le_rfl)
theorem fixes_one (g : F) : g.val 1 = 1 := g.property.2 1 (.inr le_rfl)

def restrict (g : F) (x : Points) : Points :=
  ⟨g.val x.val, (fixes_zero g) ▸ g.val.strictMono x.property.1,
    (fixes_one g) ▸ g.val.strictMono x.property.2⟩

def action : OrderAction F Points where
  go g := {
    toFun := restrict g
    invFun := restrict g⁻¹
    left_inv x := Subtype.ext (g.val.symm_apply_apply x.val)
    right_inv x := Subtype.ext (g.val.apply_symm_apply x.val)
    map_rel_iff' := g.val.le_iff_le }
  unit _ := rfl
  comp _ _ _ := rfl


end DyadicAction
namespace Circle
open DyadicAction
/-- Periodic lifts of the dyadic circle maps. On each interval of length
one they agree with a globally piecewise linear map with finitely many pieces. -/
def T : Subgroup (D ≃o D) where
  carrier := {g | (∀ x : D, g (x+1) = g x + 1) ∧
    ∀ a : D, ∃ h : D ≃o D, PL h ∧ ∀ x : D, a ≤ x → x ≤ a+1 → g x = h x}
  one_mem' := ⟨fun _ => rfl,fun _ => ⟨1,pl_one,fun _ _ _ => rfl⟩⟩
  mul_mem' {g h} hg hh := by
    constructor
    · intro x
      change g (h (x+1)) = g (h x) + 1
      rw [hh.1,hg.1]
    · intro a
      obtain ⟨u,hu,eu⟩ := hh.2 a
      obtain ⟨v,hv,ev⟩ := hg.2 (h a)
      refine ⟨v*u,pl_mul hv hu,fun x hx hx' => ?_⟩
      change g (h x) = v (u x)
      rw [← eu x hx hx',ev (h x) (h.monotone hx) ((h.monotone hx').trans (hh.1 a).le)]
  inv_mem' {g} hg := by
    have hi (x : D) : g.symm (x+1) = g.symm x + 1 := by
      apply g.injective
      rw [g.apply_symm_apply,hg.1,g.apply_symm_apply]
    refine ⟨hi,fun a => ?_⟩
    obtain ⟨u,hu,eu⟩ := hg.2 (g.symm a)
    refine ⟨u⁻¹,pl_inv hu,fun x hx hx' => ?_⟩
    change g.symm x = u.symm x
    apply u.injective
    rw [← eu _ (g.symm.monotone hx) ((g.symm.monotone hx').trans (hi a).le),
      g.apply_symm_apply,u.apply_symm_apply]

end Circle
namespace DyadicAction
/-- Splice two dyadic maps at a common value. -/
theorem stitch {g h : D ≃o D} (hg : PL g) (hh : PL h) (r : D) (he : g r = h r) :
    ∃ f : D ≃o D, PL f ∧ (∀ x, x ≤ r → f x = g x) ∧ (∀ x, r ≤ x → f x = h x) := by
  classical
  let u (x : D) := if x ≤ r then g x else h x
  let v (y : D) := if y ≤ g r then g.symm y else h.symm y
  have left (x : D) (hx : x ≤ r) : u x = g x := ite_eq_left hx
  have right (x : D) (hx : r ≤ x) : u x = h x := by
    rcases hx.eq_or_lt with rfl|hxr
    · exact (left _ le_rfl).trans he
    · exact ite_eq_right hxr.not_ge
  have hmono : StrictMono u := by
    intro x y hxy
    rcases le_total y r with hy|hy
    · rw [left _ (hxy.le.trans hy), left _ hy]
      exact g.strictMono hxy
    rcases le_total r x with hx|hx
    · rw [right _ hx, right _ (hx.trans hxy.le)]
      exact h.strictMono hxy
    rw [left _ hx,right _ hy]
    rcases hx.eq_or_lt with e|e
    · rw [e,he]
      exact h.strictMono (e ▸ hxy)
    · exact (g.strictMono e).trans_le (he.le.trans (h.monotone hy))
  have hright : RightInverse v u := by
    intro y
    by_cases hy : y ≤ g r
    · rw [show v y = g.symm y from ite_eq_left hy, left]
      · exact g.apply_symm_apply y
      · exact g.le_iff_le.mp (by simpa using hy)
    · rw [show v y = h.symm y from ite_eq_right hy,right]
      · exact h.apply_symm_apply y
      · apply h.le_iff_le.mp
        rw [h.apply_symm_apply,←he]
        exact le_of_not_ge hy
  let f : D ≃o D := {
    toFun := u
    invFun := v
    left_inv := fun x => hmono.injective (hright (u x))
    right_inv := hright
    map_rel_iff' := hmono.le_iff_le }
  refine ⟨f, ?_,left,right⟩
  obtain ⟨s,hs⟩ := hg
  obtain ⟨t,ht⟩ := hh
  refine ⟨insert r (s ∪ t), fun x y hxy hfree => ?_⟩
  by_cases hy : y ≤ r
  · obtain ⟨k,hk⟩ := hs x y hxy (fun z hz => hfree z (mem_insert_of_mem (mem_union_left _ hz)))
    refine ⟨k,fun z hxz hzy => ?_⟩
    change (u z : ℚ) - (u x : ℚ) = _
    rw [left z (hzy.trans hy), left x (hxy.le.trans hy)]
    exact hk z hxz hzy
  · have hx : r ≤ x := le_of_not_gt (fun hxr => hfree r (mem_insert_self ..) ⟨hxr,lt_of_not_ge hy⟩)
    obtain ⟨k,hk⟩ := ht x y hxy (fun z hz => hfree z (mem_insert_of_mem (mem_union_right _ hz)))
    refine ⟨k,fun z hxz hzy => ?_⟩
    change (u z : ℚ) - (u x : ℚ) = _
    rw [right z (hx.trans hxz), right x hx]
    exact hk z hxz hzy

theorem dy_pow_mem (k : ℤ) : (2:ℚ)^k ∈ Subring.closure ({(1/2 : ℚ)} : Set ℚ) := by
  let S := Subring.closure ({(1/2 : ℚ)} : Set ℚ)
  have h2 : (2:ℚ) ∈ S := by
    simp [S]
  have hi : (2:ℚ)⁻¹ ∈ S := by
    rw [← one_div]
    exact Subring.subset_closure (Set.mem_singleton _)
  cases k with
  | ofNat n =>
    change (2:ℚ)^(n:ℤ) ∈ S
    rw [zpow_natCast]
    exact S.pow_mem h2 n
  | negSucc n =>
    change (2:ℚ)^(-((n+1:ℕ):ℤ)) ∈ S
    rw [zpow_neg,zpow_natCast,←inv_pow]
    exact S.pow_mem hi _

def powTwo (k : ℤ) : D := ⟨(2:ℚ)^k,dy_pow_mem k⟩

private theorem pow_cancel (k : ℤ) : powTwo (-k) * powTwo k = 1 := by
  apply Subtype.ext
  change (2:ℚ)^(-k) * (2:ℚ)^k = 1
  rw [zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))]

private theorem affine (a c : D) (k : ℤ) :
    ∃ g : D ≃o D, PL g ∧ ∀ x, g x = c + powTwo k * (x - a) := by
  have hpos : (0:ℚ) < (2:ℚ)^k := zpow_pos (by norm_num) _
  let u (x : D) := c + powTwo k * (x-a)
  let v (x : D) := a + powTwo (-k) * (x-c)
  have hmono : StrictMono u := by
    intro x y h
    change (c:ℚ) + (2:ℚ)^k * ((x:ℚ)-(a:ℚ)) < (c:ℚ) + (2:ℚ)^k * ((y:ℚ)-(a:ℚ))
    have hh : (x:ℚ) < (y:ℚ) := h
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hh (a:ℚ)) hpos) _
  let g : D ≃o D := {
    toFun := u
    invFun := v
    left_inv := by
      intro x
      dsimp [u,v]
      rw [add_sub_cancel_left,←mul_assoc,pow_cancel,one_mul,add_sub_cancel]
    right_inv := by
      intro x
      dsimp [u,v]
      rw [add_sub_cancel_left,←mul_assoc,mul_comm (powTwo k),pow_cancel,one_mul,add_sub_cancel]
    map_rel_iff' := hmono.le_iff_le }
  refine ⟨g, ⟨∅,fun x y _ _ => ⟨k,fun z _ _ => ?_⟩⟩,fun _ => rfl⟩
  change (c:ℚ) + (2:ℚ)^k * ((z:ℚ)-(a:ℚ)) - ((c:ℚ) + (2:ℚ)^k * ((x:ℚ)-(a:ℚ))) = _
  ring

/-- Interpolation with two adjacent slopes, joining a to c and b to d. -/
theorem segment {a b c d : D} (hab : a < b) (hcd : c < d) :
    ∃ g : D ≃o D, PL g ∧ g a = c ∧ g b = d := by
  have hx : 0 < (b:ℚ)-(a:ℚ) := sub_pos.mpr hab
  have hy : 0 < (d:ℚ)-(c:ℚ) := sub_pos.mpr hcd
  obtain ⟨k,hk,hk'⟩ := exists_mem_Ico_zpow (div_pos hy hx) (by norm_num : (1:ℚ) < 2)
  have hk1 := (le_div_iff₀ hx).mp hk
  have hk2 := (div_lt_iff₀ hx).mp hk'
  have hne : (2:ℚ) ≠ 0 := by norm_num
  rw [zpow_add₀ hne,zpow_one] at hk2
  have hp : 0 < (2:ℚ)^k := zpow_pos (by norm_num) _
  let p := a + powTwo (-k) * (d-c) - (b-a)
  have ep : (p:ℚ) = (a:ℚ) + (((d:ℚ)-(c:ℚ)) / (2:ℚ)^k) - ((b:ℚ)-(a:ℚ)) := by
    change (a:ℚ) + (2:ℚ)^(-k) * _ - _ = _
    rw [zpow_neg,div_eq_mul_inv ((d:ℚ)-(c:ℚ)),mul_comm ((2:ℚ)^k)⁻¹]
    rfl
  have hap : a ≤ p := by
    change (a:ℚ) ≤ (p:ℚ)
    rw [ep]
    have hl := (le_div_iff₀ hp).mpr (show ((b:ℚ)-(a:ℚ))*2^k ≤ (d:ℚ)-(c:ℚ) by
      rw [mul_comm]
      exact hk1)
    linarith
  have hpb : p ≤ b := by
    change (p:ℚ) ≤ (b:ℚ)
    rw [ep]
    have hu := (div_lt_iff₀ hp).mpr (show (d:ℚ)-(c:ℚ) < 2*((b:ℚ)-(a:ℚ))*2^k by
      linarith)
    linarith
  obtain ⟨g,hg,eg⟩ := affine a c (k+1)
  obtain ⟨h,hh,eh⟩ := affine b d k
  have pe : powTwo (k+1) = powTwo k + powTwo k := by
    apply Subtype.ext
    change (2:ℚ)^(k+1) = (2:ℚ)^k + (2:ℚ)^k
    rw [zpow_add₀ hne,zpow_one,mul_two]
  have fit : g p = h p := by
    rw [eg,eh,pe]
    have hc : powTwo k * powTwo (-k) = 1 := (mul_comm ..).trans (pow_cancel k)
    dsimp [p]
    linear_combination (d-c) * hc
  obtain ⟨f,hf,hl,hr⟩ := stitch hg hh p fit
  refine ⟨f,hf,?_,?_⟩
  · rw [hl a hap,eg,sub_self,mul_zero,add_zero]
  · rw [hr b hpb,eh,sub_self,mul_zero,add_zero]

/-- Build a piecewise linear increasing bijection from a finite order pattern.
The right endpoint is allowed to vary in the recursion. -/
private theorem interpolateBelow {I : Type} (x y : I → Points)
    (h : ∀ i j, x i ≤ x j ↔ y i ≤ y j) (s : Finset I) (b d : D)
    (hb : 0 < b) (hd : 0 < d)
    (hx : ∀ i ∈ s, (x i).val < b) (hy : ∀ i ∈ s, (y i).val < d) :
    ∃ g : D ≃o D, PL g ∧ g 0 = 0 ∧ g b = d ∧
      ∀ i ∈ s, g (x i).val = (y i).val := by
  classical
  induction s using Finset.strongInductionOn generalizing b d with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · obtain ⟨g,hg,h0,h1⟩ := segment hb hd
      exact ⟨g,hg,h0,h1,fun _ hi => (notMem_empty _ hi).elim⟩
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image x hs
    let t := s.filter (fun j => x j < x i)
    have hsub : t ⊂ s := (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨i,hi,by simp⟩
    have hx' : ∀ j ∈ t, (x j).val < (x i).val :=
      fun _ hj => (mem_filter.mp hj).2
    have hy' : ∀ j ∈ t, (y j).val < (y i).val := by
      intro j hj
      have hh : x j < x i := hx' j hj
      exact lt_of_not_ge (fun e => hh.not_ge ((h i j).mpr e))
    obtain ⟨g,hg,h0,h1,hg'⟩ := ih t hsub _ _ (x i).property.1 (y i).property.1 hx' hy'
    obtain ⟨f,hf,h2,h3⟩ := segment (hx i hi) (hy i hi)
    obtain ⟨u,hu,hl,hr⟩ := stitch hg hf (x i).val (h1.trans h2.symm)
    refine ⟨u,hu,(hl 0 (x i).property.1.le).trans h0,(hr b (hx i hi).le).trans h3,?_⟩
    intro j hj
    rw [hl _ (hmax _ hj)]
    rcases (hmax _ hj).lt_or_eq with hlt|heq
    · exact hg' _ (mem_filter.mpr ⟨hj,hlt⟩)
    · have he : y j = y i := le_antisymm ((h j i).mp heq.le) ((h i j).mp heq.ge)
      rw [heq,he,h1]

/-- Thompson's group realizes every common weak order type, including repetitions. -/
theorem interpolate {I : Type} [Fintype I] (x y : I → Points)
    (h : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    ∃ g : F, ∀ i, action.go g (x i) = y i := by
  have h01 : (0:D) < 1 := show (0:ℚ) < 1 from zero_lt_one
  obtain ⟨g,hg,h0,h1,hg'⟩ := interpolateBelow x y h univ 1 1 h01 h01
    (fun i _ => (x i).property.2) (fun i _ => (y i).property.2)
  obtain ⟨f,hf,hl,hr⟩ := stitch pl_one hg 0 h0.symm
  obtain ⟨u,hu,ul,ur⟩ := stitch hf pl_one 1 ((hr 1 h01.le).trans h1)
  have hsup : Supported u 0 1 := by
    intro a ha
    rcases ha with hle|hge
    · exact (ul a (hle.trans h01.le)).trans (hl a hle)
    · exact ur a hge
  refine ⟨⟨u,hu,hsup⟩, fun i => Subtype.ext ?_⟩
  change u (x i).val = (y i).val
  rw [ul _ (x i).property.2.le, hr _ (x i).property.1.le, hg' i (mem_univ _)]

theorem oligo : Oligo (Set.range action.go) := by
  classical
  intro n
  let seq (p : (Fin n → Points) × (Fin n → Points)) : Fin n ⊕ Fin n → Points :=
    Sum.elim p.1 p.2
  let code (p : (Fin n → Points) × (Fin n → Points)) (i j : Fin n ⊕ Fin n) :=
    decide (seq p i ≤ seq p j)
  let e := Fintype.equivFin ((Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Bool)
  refine ⟨_,fun a => e (code a),fun p q he => ?_⟩
  have he' := e.injective he
  obtain ⟨g,hg⟩ := interpolate (seq p) (seq q) (by
    intro i j
    have hh := congrFun (congrFun he' i) j
    simpa [code] using hh)
  exact ⟨action.go g, ⟨g,rfl⟩,fun i => hg (.inl i),fun i => hg (.inr i)⟩

theorem infinite_points : Infinite Points := by
  let half : D := ⟨1/2,Subring.subset_closure (Set.mem_singleton _)⟩
  have hh : (0:D) < half ∧ half < 1 := by
    change (0:ℚ) < 1/2 ∧ (1:ℚ)/2 < 1
    norm_num
  let : Nonempty Points := ⟨⟨half, hh⟩⟩
  let : NoMaxOrder Points := by
    constructor
    intro x
    let y := (x.val + 1) * half
    have hx : (x.val:ℚ) < 1 := x.property.2
    have hy : x.val < y := by
      change (x.val:ℚ) < ((x.val:ℚ)+1) * (1/2)
      linarith
    have hz : y < 1 := by
      change ((x.val:ℚ)+1) * (1/2) < 1
      linarith
    exact ⟨⟨y,x.property.1.trans hy,hz⟩,hy⟩
  infer_instance

/-- A subgroup on an arbitrary dyadic interval with internal marked points.
For an empty set this is a rescaled copy of Thompson's group. -/
private def block (a b : D) (s : Finset D) : Subgroup (D ≃o D) where
  carrier := {g | PL g ∧ Supported g a b ∧ ∀ x ∈ s, g x = x}
  one_mem' := ⟨F.one_mem.1, fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨pl_mul hg.1 hh.1, ?_, ?_⟩
    · intro y hy
      change g (h y) = y
      rw [hh.2.1 y hy, hg.2.1 y hy]
    · intro y hy
      change g (h y) = y
      rw [hh.2.2 y hy, hg.2.2 y hy]
  inv_mem' {g} hg := by
    refine ⟨pl_inv hg.1, ?_, ?_⟩
    · intro y hy
      exact g.symm_apply_eq.mpr (hg.2.1 y hy).symm
    · intro y hy
      exact g.symm_apply_eq.mpr (hg.2.2 y hy).symm

private theorem clip_left {g : D ≃o D} {x : D} (hx : g x = x) (hp : PL g) :
    ∃ f : D ≃o D, PL f ∧ (∀ y, y ≤ x → f y = g y) ∧ (∀ y, x ≤ y → f y = y) := by
  exact stitch hp pl_one x hx

private theorem block_conj {a b c d : D} {g h : D ≃o D} (_hg : PL g)
    (ha : g a = c) (hb : g b = d) (hh : Supported h a b) :
    Supported (g * h * g⁻¹) c d := by
  intro y hy
  have h' : g.symm y ≤ a ∨ b ≤ g.symm y := by
    rw [g.symm_apply_le, g.le_symm_apply, ha,hb]
    exact hy
  change g (h (g.symm y)) = y
  rw [hh _ h',g.apply_symm_apply]

private theorem atom_equiv {a b : D} (h : a < b) :
    Nonempty (block a b ∅ ≃* F) := by
  obtain ⟨g,hg,ha,hb⟩ := segment h (show (0 : D) < 1 from (show (0 : ℚ) < 1 from zero_lt_one))
  have ha' : (g⁻¹) 0 = a := g.symm_apply_eq.mpr ha.symm
  have hb' : (g⁻¹) 1 = b := g.symm_apply_eq.mpr hb.symm
  refine ⟨{
    toFun := fun f => ⟨g * f.val * g⁻¹,pl_mul (pl_mul hg f.property.1) (pl_inv hg),
      block_conj hg ha hb f.property.2.1⟩
    invFun := fun f => ⟨g⁻¹ * f.val * g,pl_mul (pl_mul (pl_inv hg) f.property.1) hg,
      by simpa only [inv_inv] using block_conj (pl_inv hg) ha' hb' f.property.2,
      fun _ hx => False.elim (notMem_empty _ hx)⟩
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_
  }⟩
  · intro f
    apply Subtype.ext
    change g⁻¹ * (g * f.val * g⁻¹) * g = f.val
    simp [mul_assoc]
  · intro f
    apply Subtype.ext
    change g * (g⁻¹ * f.val * g) * g⁻¹ = f.val
    simp [mul_assoc]
  · intro f h
    apply Subtype.ext
    change g * (f.val * h.val) * g⁻¹ = (g * f.val * g⁻¹) * (g * h.val * g⁻¹)
    simp [mul_assoc]

private theorem sep_comm {a b x : D} {u v : D ≃o D}
    (hu : Supported u a x) (hv : Supported v x b) : u * v = v * u := by
  apply OrderIso.ext
  funext y
  change u (v y) = v (u y)
  rcases le_total y x with h | h
  · have h' : u y ≤ x := (u.monotone h).trans (hu _ (.inr le_rfl)).le
    rw [hv y (.inl h), hv _ (.inl h')]
  · have h' : x ≤ v y := (hv _ (.inl le_rfl)).ge.trans (v.monotone h)
    rw [hu y (.inr h), hu _ (.inr h')]

/-- Splicing supported maps at one fixed point. -/
private theorem split_block {a b x : D} {s : Finset D}
    (ha : a < x) (hb : x < b) (hs : ∀ y ∈ s, x < y) :
    Nonempty (block a b (insert x s) ≃* (block a x ∅ × block x b s)) := by
  let splice : (block a x ∅ × block x b s) →* block a b (insert x s) :=
    MonoidHom.mk' (fun t => ⟨t.1.val * t.2.val,pl_mul t.1.property.1 t.2.property.1,by
      intro y hy
      change t.1.val (t.2.val y) = y
      rcases hy with h | h
      · rw [t.2.property.2.1 y (.inl (h.trans ha.le)), t.1.property.2.1 y (.inl h)]
      · rw [t.2.property.2.1 y (.inr h), t.1.property.2.1 y (.inr (hb.le.trans h))],
      by
      intro y hy
      change t.1.val (t.2.val y) = y
      rcases mem_insert.mp hy with rfl | h
      · rw [t.2.property.2.1 _ (.inl le_rfl), t.1.property.2.1 _ (.inr le_rfl)]
      · rw [t.2.property.2.2 y h, t.1.property.2.1 y (.inr (hs _ h).le)]⟩)
    (by
      intro u v
      apply Subtype.ext
      change u.1.val * v.1.val * (u.2.val * v.2.val) = u.1.val * u.2.val * (v.1.val * v.2.val)
      rw [← mul_assoc, mul_assoc u.1.val, sep_comm v.1.property.2.1 u.2.property.2.1, mul_assoc,
        mul_assoc, mul_assoc])
  refine ⟨(MulEquiv.ofBijective splice ⟨?_,?_⟩).symm⟩
  · intro u v e
    have he : u.1.val * u.2.val = v.1.val * v.2.val := congrArg Subtype.val e
    have h1 : u.1.val = v.1.val := by
      apply OrderIso.ext
      funext y
      rcases le_total y x with h | h
      · have he' := DFunLike.congr_fun he y
        change u.1.val (u.2.val y) = v.1.val (v.2.val y) at he'
        rwa [u.2.property.2.1 y (.inl h), v.2.property.2.1 y (.inl h)] at he'
      · rw [u.1.property.2.1 y (.inr h), v.1.property.2.1 y (.inr h)]
    rw [h1] at he
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (mul_left_cancel he))
  · intro g
    have hx := g.property.2.2 x (mem_insert_self x s)
    obtain ⟨f,hf,hl,hr⟩ := clip_left hx g.property.1
    have hL : f ∈ block a x ∅ := by
      refine ⟨hf,?_,fun _ hy => False.elim (notMem_empty _ hy)⟩
      intro y hy
      rcases hy with h | h
      · exact (hl _ (h.trans ha.le)).trans (g.property.2.1 y (.inl h))
      · exact hr _ h
    have hR : f⁻¹ * g.val ∈ block x b s := by
      refine ⟨pl_mul (pl_inv hf) g.property.1, ?_, ?_⟩
      · intro y hy
        apply f.symm_apply_eq.mpr
        rcases hy with h | h
        · exact (hl y h).symm
        · exact (g.property.2.1 y (.inr h)).trans (hr y (hb.le.trans h)).symm
      · intro y hy
        apply f.symm_apply_eq.mpr
        exact (g.property.2.2 y (mem_insert_of_mem hy)).trans (hr y (hs _ hy).le).symm
    refine ⟨(⟨f,hL⟩,⟨_,hR⟩),Subtype.ext ?_⟩
    change f * (f⁻¹ * g.val) = g.val
    exact mul_inv_cancel_left _ _

private def oneCopy : F ≃* (Fin 1 → F) where
  toFun f _ := f
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := funext fun i => congrArg u (Subsingleton.elim (0 : Fin 1) i)
  map_mul' _ _ := rfl

private def anotherCopy (n : ℕ) : F × (Fin n → F) ≃* (Fin (n+1) → F) :=
  { Fin.consEquiv (fun _ : Fin (n+1) => F) with
    map_mul' := by
      intro a b
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl }

private theorem split_many (s : Finset D) {a b : D} (hab : a < b)
    (hs : ∀ y ∈ s, a < y ∧ y < b) : Nonempty (block a b s ≃* (Fin (s.card+1) → F)) := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let x := s.min' h
      have hx : x ∈ s := min'_mem s h
      have hxs : ∀ y ∈ s.erase x, x < y := by
        intro y hy
        obtain ⟨hyx,hy⟩ := mem_erase.mp hy
        exact lt_of_le_of_ne (min'_le _ _ hy) (Ne.symm hyx)
      obtain ⟨hax,hxb⟩ := hs _ hx
      obtain ⟨e⟩ := split_block hax hxb hxs
      rw [insert_erase hx] at e
      obtain ⟨el⟩ := atom_equiv hax
      obtain ⟨er⟩ := ih _ (erase_ssubset hx) hxb (fun y hy =>
        ⟨hxs _ hy, (hs y (mem_of_mem_erase hy)).2⟩)
      rw [← card_erase_add_one hx]
      exact ⟨(e.trans (MulEquiv.prodCongr el er)).trans (anotherCopy _)⟩
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      obtain ⟨e⟩ := atom_equiv hab
      exact ⟨e.trans oneCopy⟩

private def forgetSubtype (s : Finset Points) :
    keep action s ≃* block 0 1 (s.image (fun x => x.val)) where
  toFun g := ⟨g.val.val,g.val.property.1,g.val.property.2,by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact congrArg Subtype.val (g.property x hx)⟩
  invFun g := ⟨⟨g.val,g.property.1,g.property.2.1⟩,fun x hx =>
    Subtype.ext (g.property.2.2 x.val (mem_image_of_mem (fun x : Points => x.val) hx))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem stabilizer_exists (s : Finset Points) :
    Nonempty (keep action s ≃* (Fin (s.card+1) → F)) := by
  have h := split_many (s.image (fun x => x.val)) (a := 0) (b := 1)
    (show (0 : ℚ) < 1 from zero_lt_one) (by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property)
  rw [card_image_of_injective _ (fun _ _ e => Subtype.ext e)] at h
  exact ⟨(forgetSubtype s).trans (Classical.choice h)⟩

/-- The finite pointwise stabilizer is the product of one copy of Thompson's
group for every gap between consecutive marked points and endpoints. -/
def stabilizer (s : Finset Points) : keep action s ≃* (Fin (s.card+1) → F) :=
  Classical.choice (stabilizer_exists s)

/-- The finite powers version of Brown's finiteness input. -/
def BrownInput : Prop := ∀ r : ℕ, AllF (Fin (r+1) → F)

theorem pointwise_all (hb : BrownInput) (s : Finset Points) : AllF (keep action s) := by
  intro m
  obtain ⟨Y,t,t2,conn,cw,hc,⟨y,⟨f⟩⟩,he⟩ := hb s.card m
  exact ⟨Y,t,t2,conn,cw,hc,⟨y,⟨f.trans (stabilizer s).symm⟩⟩,he⟩

/-- The concrete group supplies the ordered seed once its powers are of type F∞. -/
theorem order_input (brown : BrownInput) : OrderInput :=
  ⟨Points, F, inferInstance, infinite_points, inferInstance, action, oligo, pointwise_all brown⟩

theorem concrete_orbits (n : ℕ) :
    Surjective (character action (slope n)) ∧
    ∀ m, OrbitTest (arrows action 2) (coord action (slope n)).ker m ↔ m ≤ n := by
  let : Infinite Points := infinite_points
  exact epimorphism_and_orbits action oligo n

theorem concrete_reduction (brown : BrownInput) (km : GraphWreathInput) :
    SingleGroup ∧ ProperFamily :=
  schesler_reduction (order_input brown) km

end DyadicAction

section Geometric
variable {G Y : Type}

/-- Nonzero real characters with the topology of pointwise convergence. -/
def RealCharacter (G : Type) [Group G] (χ : G → ℝ) : Prop :=
  (∀ g h, χ (g*h) = χ g + χ h) ∧ ∃ g, χ g ≠ 0

/-- Sphere maps into V in dimensions strictly below m are nullhomotopic
in W. The cube boundary is the unit sphere for the sup norm. -/
def Fills [TopologicalSpace Y] (m : ℕ) (V W : Set Y) : Prop :=
  ∀ k : ℕ, k < m → ∀ f : ↥(Metric.sphere (0 : Fin (k+1) → ℝ) 1) → Y,
    Continuous f → (∀ x, f x ∈ V) →
    ∃ (y : Y) (h : unitInterval × ↥(Metric.sphere (0 : Fin (k+1) → ℝ) 1) → Y),
      Continuous h ∧ (∀ x, h (0,x) = f x) ∧ (∀ x, h (1,x) = y) ∧ ∀ p, h p ∈ W

/-- A free proper cellular action with finitely many orbits of cells in
each dimension, preserving the parametrizations of characteristic maps. -/
def FiniteCellAction (G : Type) [Group G] [TopologicalSpace Y]
    (cw : Topology.CWComplex (Set.univ : Set Y)) (r : G → Y → Y) : Prop :=
  (∀ y, r 1 y = y) ∧ (∀ a b y, r (a*b) y = r a (r b y)) ∧
  (∀ a, Continuous (r a)) ∧ (∀ a y, r a y = y → a = 1) ∧
  (∀ K : Set Y, IsCompact K → {a | ∃ y ∈ K, r a y ∈ K}.Finite) ∧
  (∀ a n (i : cw.cell n), ∃ j : cw.cell n, ∀ x ∈ Metric.closedBall 0 1,
    r a (cw.map n i x) = cw.map n j x) ∧
  (∀ n, Few (fun i j : cw.cell n => ∃ a, ∀ x ∈ Metric.closedBall 0 1,
    r a (cw.map n i x) = cw.map n j x))

/-- Geometric homotopical Sigma, with essentially connected superlevels. -/
def InSigma (G : Type) [Group G] (χ : G → ℝ) (m : ℕ) : Prop :=
  RealCharacter G χ ∧ (m = 0 ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (cw : Topology.CWComplex (Set.univ : Set Y)) (r : G → Y → Y) (h : Y → ℝ),
      Nonempty Y ∧ (∀ i > m, IsEmpty (cw.cell i)) ∧
      Fills m (Set.univ : Set Y) Set.univ ∧ FiniteCellAction G cw r ∧
      Continuous h ∧ (∀ g y, h (r g y) = χ g + h y) ∧
      ∀ t : ℝ, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y})

/-- Openness relative to nonzero characters. -/
def LimitOpen (G : Type) [Group G] : Prop :=
  ∃ s : Set (G → ℝ), IsOpen s ∧ ∀ χ, RealCharacter G χ → (χ ∈ s ↔ ∀ m, InSigma G χ m)

/-- All three properties on the same group. -/
def ThreeProperties (G : Type) [Group G] : Prop :=
  AllF G ∧ (∀ m, ∃ χ, InSigma G χ m ∧ ¬ InSigma G χ (m+1)) ∧ ¬ LimitOpen G ∧
    ∃ H : ℕ → Subgroup G, Injective H ∧
    ∀ n, (H n).index = n+2 ∧ H n ≠ ⊤ ∧ ∃ f : H n →* Multiplicative ℤ,
      Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1)

end Geometric

/-- Discrete kernel criterion in the direction used for exclusions. -/
def DiscreteInput : Prop :=
  ∀ (G : Type) [Group G] (χ : G →* Multiplicative ℤ), AllF G → Surjective χ →
    ∀ m, InSigma G (fun g => ((χ g).toAdd : ℝ)) m →
      InSigma G (fun g => -((χ g).toAdd : ℝ)) m → TypeF χ.ker m

/-- Sufficient condition from nonzero central values on clique stabilizers. -/
def CentralActionInput : Prop :=
  ∀ (H V : Type) [Group H] (L : GraphAction H V) (χ : H → ℝ) (m : ℕ),
    AllF (ProductGroup L) → RealCharacter H χ → OrbitTest L ⊤ m →
    (∀ n, ∀ a : Fin n → V, AllF (pointFix L ⊤ a)) →
    (∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t) →
    InSigma (ProductGroup L) (fun g => χ g.right) m

/-- Real character from a translation covector. -/
def realLift (A : OrderAction U X) (w : Fin d → ℝ) (g : Ambient A d) : ℝ :=
  evalR w (Z g.right)

section SigmaInvariance
variable {G K : Type} [Group G] [Group K]

private theorem sigma_pullback (e : K ≃* G) {χ : G → ℝ} (hc : InSigma G χ m) :
    InSigma K (fun g => χ (e g)) m := by
  obtain ⟨⟨ha,x,hx⟩,h⟩ := hc
  refine ⟨⟨fun g k => by simp only [map_mul,ha],e.symm x,by simpa using hx⟩,?_⟩
  rcases h with hz|⟨Y,tY,t2,cw,r,u,hY,hd,hf,⟨h1,hm,hc,free,proper,cell,orb⟩,hu,he,hfill⟩
  · exact Or.inl hz
  right
  refine ⟨Y,tY,t2,cw,(fun g => r (e g)),u,hY,hd,hf,?_,hu,fun g => he (e g),hfill⟩
  refine ⟨fun y => by simp only [map_one,h1],fun a b y => by simp only [map_mul,hm],
    fun a => hc (e a),fun a y hy => e.injective ((free _ y hy).trans (map_one e).symm),
    fun S hS => ?_,fun a => cell (e a),fun n => ?_⟩
  · exact (proper S hS).preimage e.injective.injOn
  · obtain ⟨k,f,h⟩ := orb n
    refine ⟨k,f,fun a b h' => ?_⟩
    obtain ⟨g,hg⟩ := h a b h'
    exact ⟨e.symm g,by simpa using hg⟩

/-- The geometric condition is invariant under group isomorphism. -/
theorem sigma_precomp (e : K ≃* G) (χ : G → ℝ) (m : ℕ) :
    InSigma K (fun g => χ (e g)) m ↔ InSigma G χ m := by
  refine ⟨fun h => ?_,sigma_pullback e⟩
  simpa using sigma_pullback e.symm h

private theorem sigma_dilate {χ : G → ℝ} {t : ℝ} (ht : 0 < t) (hc : InSigma G χ m) :
    InSigma G (fun g => t * χ g) m := by
  obtain ⟨⟨ha,x,hx⟩,h⟩ := hc
  refine ⟨⟨fun g k => by simp only [ha,mul_add],x,mul_ne_zero ht.ne' hx⟩,?_⟩
  rcases h with hz|⟨Y,tY,t2,cw,r,u,hY,hd,hf,ha,hu,he,hfill⟩
  · exact Or.inl hz
  right
  refine ⟨Y,tY,t2,cw,r,(fun y => t * u y),hY,hd,hf,ha,continuous_const.mul hu,
    fun g y => by simp only [he,mul_add],fun a => ?_⟩
  obtain ⟨b,hb,hf'⟩ := hfill (a/t)
  refine ⟨t*b,(mul_comm t b).trans_le ((le_div_iff₀ ht).mp hb),?_⟩
  have hs : {y | a ≤ t * u y} = {y | a/t ≤ u y} := by
    ext y
    simp only [Set.mem_ofPred_eq,div_le_iff₀ ht,mul_comm t]
  have ht' : {y | t*b ≤ t*u y} = {y | b ≤ u y} := by
    ext y
    exact mul_le_mul_iff_right₀ ht
  rw [hs,ht']
  exact hf'

/-- Positive changes of scale preserve the filtration condition. -/
theorem sigma_scale (χ : G → ℝ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    InSigma G (fun g => t * χ g) m ↔ InSigma G χ m := by
  refine ⟨fun h => ?_,sigma_dilate ht⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] using sigma_dilate (inv_pos.mpr ht) h
end SigmaInvariance

section Antipode

variable (A : OrderAction U X)

def flipArrow (a : Arrow X d) : Arrow X d := { a with k := -a.k }

def flipActors (g : Actors A d) : Actors A d :=
  (⟨g.1.left⁻¹,g.1.right⟩,g.2⁻¹)

theorem flipActors_mul (g h : Actors A d) :
    flipActors A (g*h) = flipActors A g * flipActors A h := by
  apply Prod.ext
  · apply SemidirectProduct.ext
    · change (g.1.left * gauges A g.1.right h.1.left)⁻¹ =
        g.1.left⁻¹ * gauges A g.1.right h.1.left⁻¹
      rw [mul_inv_rev,map_inv,mul_comm]
    · rfl
  · change (g.2*h.2)⁻¹ = g.2⁻¹ * h.2⁻¹
    rw [mul_inv_rev,mul_comm]

theorem flip_shift (g : Actors A d) (a : Arrow X d) :
    flipArrow (shift A g a) = shift A (flipActors A g) (flipArrow a) := by
  refine Arrow.ext rfl rfl rfl rfl ?_
  have hb : B (flipActors A g) = -B g := rfl
  have hz : Z (flipActors A g) = -Z g := rfl
  have hr : (flipActors A g).1.right = g.1.right := rfl
  simp only [flipArrow,shift,hb,hz,hr,neg_apply,pair,Pi.neg_apply,mul_neg,sum_neg_distrib]
  ring

def flipLetters (d : ℕ) : RAAG (arrows A d) →* RAAG (arrows A d) :=
  PresentedGroup.toGroup (f:= fun x => letter (arrows A d) (flipArrow x)) (by
    rintro r ⟨a,b,he,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    exact commute_letter (arrows A d) (a:=flipArrow a) (b:=flipArrow b) he)

theorem flip_letter (a : Arrow X d) :
    flipLetters A d (letter (arrows A d) a) = letter (arrows A d) (flipArrow a) :=
  PresentedGroup.toGroup.of _

theorem flip_twice (d : ℕ) :
    (flipLetters A d).comp (flipLetters A d) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  change flipLetters A d (flipLetters A d (letter (arrows A d) a)) = letter (arrows A d) a
  rw [flip_letter, flip_letter]
  exact congrArg (letter (arrows A d)) (Arrow.ext rfl rfl rfl rfl (neg_neg _))

theorem flip_permute (g : Actors A d) :
    (flipLetters A d).comp (permute (arrows A d) g) =
      (permute (arrows A d) (flipActors A g)).comp (flipLetters A d) := by
  apply PresentedGroup.ext
  intro a
  change flipLetters A d (permute (arrows A d) g (letter (arrows A d) a)) =
    permute (arrows A d) (flipActors A g) (flipLetters A d (letter (arrows A d) a))
  rw [perm_letter, flip_letter, flip_letter, perm_letter]
  exact congrArg (letter (arrows A d)) (flip_shift A g a)

def flipGroup (g : Ambient A d) : Ambient A d :=
  ⟨flipLetters A d g.left,flipActors A g.right⟩

theorem flip_invol (d : ℕ) : Involutive (flipGroup (d:=d) A) := by
  intro g
  apply SemidirectProduct.ext
  · exact DFunLike.congr_fun (flip_twice A d) g.left
  · apply Prod.ext
    · apply SemidirectProduct.ext
      · exact inv_inv _
      · rfl
    · exact inv_inv _

/-- Negating the lamp values, integer arrow labels and translation
coordinates simultaneously gives a group automorphism. -/
def antipode (d : ℕ) : Ambient A d ≃* Ambient A d where
  toFun := flipGroup A
  invFun := flipGroup A
  left_inv := flip_invol A d
  right_inv := flip_invol A d
  map_mul' g h := by
    apply SemidirectProduct.ext
    · change flipLetters A d (g.left * permute (arrows A d) g.right h.left) =
        flipLetters A d g.left * permute (arrows A d) (flipActors A g.right) (flipLetters A d h.left)
      rw [map_mul]
      exact congrArg (flipLetters A d g.left * ·) (DFunLike.congr_fun (flip_permute A g.right) h.left)
    · exact flipActors_mul A _ _

end Antipode

/-- Central representatives of the witnesses to nonvanishing.
The marked lamp projection keeps the entire translation coordinate. -/
theorem central_witnesses (A : OrderAction U X) (w : Fin d → ℝ)
    (hnv : Nonvanishing A w m) (n : ℕ) (hn : n ≤ m) (a : Cliques (arrows A d) n) :
    ∃ b : pointFix (arrows A d) ⊤ a.val, (∀ t, Commute b t) ∧ evalR w (Z b.val) ≠ 0 := by
  have he : (⊤ : Subgroup (Actors A d)) = over A ⊤ := by ext; exact iff_of_true trivial trivial
  have h := hnv n hn a
  rw [he] at h ⊢
  obtain ⟨g,hg,hne⟩ := h
  obtain ⟨b,hb,hc⟩ := central_readout A ⊤ a.val ⟨g,hg⟩
  have hz : Z b.val = Z g := by
    funext i
    exact congrFun (congrArg Multiplicative.toAdd hb) (Sum.inr i)
  exact ⟨b,hc,by rw [hz];exact hne⟩

theorem real_coord_character (A : OrderAction U X) (w : Fin d → ℝ) (hw : w ≠ 0) :
    RealCharacter (Actors A d) (fun g => evalR w (Z g)) := by
  refine ⟨fun g h => ?_,?_⟩
  · change evalR w (Z g + Z h) = _
    simp [evalR,mul_add,sum_add_distrib]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    refine ⟨(1,Multiplicative.ofAdd (step (i,false))),?_⟩
    change evalR w (step (i,false)) ≠ 0
    simpa [evalR,step,mul_ite] using hi

theorem real_lift_character (A : OrderAction U X) (w : Fin d → ℝ) (hw : w ≠ 0) :
    RealCharacter (Ambient A d) (realLift A w) := by
  obtain ⟨h,g,hg⟩ := real_coord_character A w hw
  exact ⟨fun x y => h x.right y.right,⟨1,g⟩,hg⟩

theorem real_lift_integral (A : OrderAction U X) (w : Fin d → ℝ) {v : Vec d}
    {t : ℝ} (he : ∀ i, w i = t * (v i : ℝ)) (g : Ambient A d) :
    realLift A w g = t * ((character A v g).toAdd : ℝ) := by
  change evalR w (Z g.right) = t * (pair v (Z g.right) : ℝ)
  simp only [evalR,pair,Int.cast_sum,Int.cast_mul,mul_sum,he,mul_assoc]

theorem real_lift_antipode (A : OrderAction U X) (w : Fin d → ℝ) (g : Ambient A d) :
    realLift A w (antipode A d g) = -realLift A w g := by
  change evalR w (- Z g.right) = -evalR w (Z g.right)
  simp [evalR,sum_neg_distrib]

section SigmaFormula
variable [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hf : ∀ s, AllF (keep A s))
    (km : GraphWreathInput) (dc : DiscreteInput) (ca : CentralActionInput)

include hp hf km dc ca

/-- On translation characters the geometric test is exactly nonvanishing
on the clique stabilizers. This statement uses three explicit inputs. -/
theorem sigma_nonvanishing (hd : 0 < d) (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    InSigma (Ambient A d) (realLift A w) m ↔ Nonvanishing A w m := by
  have crit := artin_criterion km
  have hm := fun s => marked_all A s hp hf crit
  have hall := ambient_all A hp hm crit hd
  constructor
  · intro hs
    apply (stabilizer_rays A hd w hw m).mpr
    rintro v hv hvw ⟨t,ht,he⟩
    have ee : realLift A w = fun g => t * ((character A v g).toAdd : ℝ) :=
      funext (real_lift_integral A w he)
    have ha := (sigma_precomp (antipode A d) (realLift A w) m).mpr hs
    have ee' : (fun g => realLift A w (antipode A d g)) =
        fun g => t * -((character A v g).toAdd : ℝ) := by
      funext g
      rw [real_lift_antipode,real_lift_integral A w he,mul_neg]
    rw [ee] at hs
    rw [ee'] at ha
    have hk := dc _ (character A v) hall (character_onto A hv) m
      ((sigma_scale _ ht m).mp hs) ((sigma_scale _ ht m).mp ha)
    exact (Nat.not_lt_of_ge hvw) ((kernel_threshold A hp hm crit hd hv m).mp hk)
  · intro hnv
    have he : (⊤ : Subgroup (Actors A d)) = over A ⊤ := by ext; exact iff_of_true trivial trivial
    have hs : ∀ n, ∀ a : Fin n → Arrow X d, AllF (pointFix (arrows A d) ⊤ a) := by
      rw [he]
      exact fun _ a => stabilizers_from_criterion A hm crit ⊤ a
    have ho : OrbitTest (arrows A d) ⊤ m := by
      rw [he,action_test A hd]
      exact all_translations hp d m
    apply ca _ _ (arrows A d) (fun g => evalR w (Z g)) m hall
      (real_coord_character A w hw) ho hs
    intro n hn a
    obtain ⟨b,hb,hne⟩ := central_witnesses A w hnv n hn a
    exact ⟨b,hne,hb⟩

/-- Exact omitted primitive integral rays on the translation subspace. -/
theorem sigma_formula (hd : 0 < d) (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    InSigma (Ambient A d) (realLift A w) m ↔
      ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v :=
  (sigma_nonvanishing A hp hf km dc ca hd w hw m).trans (stabilizer_rays A hd w hw m)

end SigmaFormula

/-- The proper finite-index witnesses can all be chosen inside this
specific group, without changing the ambient group used for the rays. -/
theorem proper_in_ambient [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hf : ∀ s, AllF (keep A s)) (km : GraphWreathInput) :
    ∃ K : ℕ → Subgroup (Ambient A 2), Injective K ∧
      ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
        Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1) := by
  have crit := artin_criterion km
  have hm := fun s => marked_all A s hp hf crit
  have main : ∀ n : ℕ, ∃ K : Subgroup (Ambient A 2), K.index = n+2 ∧ K ≠ ⊤ ∧
      ∃ f : K →* Multiplicative ℤ, Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1) := by
    intro n
    have h : Primitive (slope n) := ⟨step (1,false),by simp [pair,step,slope]⟩
    have ht := kernel_threshold A hp hm crit (by decide : 0 < 2) h
    have hw : weight (slope n) = n+1 := by simp [weight,Fin.sum_univ_two,slope]
    obtain ⟨K,hi,hK,f,hf',⟨e⟩⟩ := finite_cover _ (character_onto A h) n
    refine ⟨K,hi,hK,f,hf',typeF_equiv e.symm ((ht n).mpr (by omega)),fun h' => ?_⟩
    have := (ht _).mp (typeF_equiv e h')
    omega
  choose K hK using main
  refine ⟨K,?_,hK⟩
  intro i j he
  have hi := (hK i).1
  rw [he,(hK j).1] at hi
  omega

/-- The slopes (x,1) form a continuous family for the topology of
pointwise convergence on real functions on the ambient group. -/
def sigmaPath (A : OrderAction U X) (x : ℝ) : Ambient A 2 → ℝ :=
  realLift A (fun i : Fin 2 => if i = 0 then x else 1)

private theorem slope_nonzero (x : ℝ) :
    (fun i : Fin 2 => if i = 0 then x else (1 : ℝ)) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

theorem sigmaPath_character (A : OrderAction U X) (x : ℝ) :
    RealCharacter (Ambient A 2) (sigmaPath A x) :=
  real_lift_character A _ (slope_nonzero x)

theorem continuous_sigmaPath (A : OrderAction U X) : Continuous (sigmaPath A) := by
  apply continuous_pi
  intro g
  change Continuous (fun x : ℝ =>
    evalR (fun i : Fin 2 => if i = 0 then x else 1) (Z g.right))
  simp only [evalR,Fin.sum_univ_two,ite_true,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),one_mul]
  exact (continuous_id.mul continuous_const).add continuous_const

section Three
variable [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hf : ∀ s, AllF (keep A s))
    (km : GraphWreathInput) (dc : DiscreteInput) (ca : CentralActionInput)
include hp hf km dc ca

theorem sigma_chart (x : ℝ) (m : ℕ) :
    InSigma (Ambient A 2) (sigmaPath A x) m ↔ x ∈ Chart A m :=
  sigma_nonvanishing A hp hf km dc ca (by decide : 0 < 2) _ (slope_nonzero x) m

/-- The full intersection pulls back to the irrationals on the chart. -/
theorem sigma_chart_limit :
    {x : ℝ | ∀ m, InSigma (Ambient A 2) (sigmaPath A x) m} = {x | Irrational x} := by
  rw [← (chart_limit A).1]
  ext x
  rw [Set.mem_iInter]
  exact forall_congr' (sigma_chart A hp hf km dc ca x)

/-- The strict drops, the failure of relative openness in the full
character space, and all the finite-cover witnesses occur in one group. -/
theorem three_properties : ThreeProperties (Ambient A 2) := by
  have crit := artin_criterion km
  have hm := fun s => marked_all A s hp hf crit
  refine ⟨ambient_all A hp hm crit (by decide),fun m => ?_,?_,proper_in_ambient A hp hf km⟩
  · by_contra h
    apply (chart_strict A m).2
    intro x hx
    apply (sigma_chart A hp hf km dc ca x (m+1)).mp
    by_contra h'
    exact h ⟨sigmaPath A x,(sigma_chart A hp hf km dc ca x m).mpr hx,h'⟩
  · rintro ⟨s,hs,hspec⟩
    have he : (⋂ m : ℕ, Chart A m) = sigmaPath A ⁻¹' s := by
      ext x
      rw [Set.mem_iInter,Set.mem_preimage,hspec _ (sigmaPath_character A x)]
      exact (forall_congr' (sigma_chart A hp hf km dc ca x)).symm
    apply (chart_limit A).2.2.2
    rw [he]
    exact hs.preimage (continuous_sigmaPath A)
end Three

/-- The three conclusions for a fixed group, conditional on four general inputs. -/
theorem schesler_three (brown : DyadicAction.BrownInput) (km : GraphWreathInput)
    (disc : DiscreteInput) (suff : CentralActionInput) :
    ThreeProperties (Ambient DyadicAction.action 2) := by
  let : Infinite DyadicAction.Points := DyadicAction.infinite_points
  exact three_properties _ DyadicAction.oligo (DyadicAction.pointwise_all brown) km disc suff

namespace Bar
variable {G R : Type} [Group G] [CommRing R]

/-- Alternating deletion of one vertex of a homogeneous bar simplex. -/
def del (b : List G → R) : List G → R
  | [] => 0
  | x :: xs => b xs - del (fun ys => b (x :: ys)) xs

/-- Homogeneous cochains invariant under simultaneous left translation. -/
def Fixed (b : List G → R) (r : ℕ) : Prop :=
  ∀ g : G, ∀ l : List G, l.length = r → b (l.map (g * ·)) = b l

/-- An infinite linearly independent family in degree n cohomology with
trivial coefficients. Each cochain is a cocycle. A finite linear combination
which is a coboundary must have all its coefficients zero. -/
def IndependentClasses (G R : Type) [Group G] [CommRing R] (n : ℕ) : Prop :=
  ∃ z : ℕ → List G → R, (∀ i, Fixed (z i) (n+1) ∧
    ∀ l, l.length = n+2 → del (z i) l = 0) ∧
    ∀ (s : Finset ℕ) (a : ℕ → R) (b : List G → R), Fixed b n →
      (∀ l : List G, l.length = n+1 → ∑ i ∈ s, a i * z i l = del b l) →
      ∀ i ∈ s, a i = 0

def prism (g : G) (b : List G → R) : List G → R
  | [] => 0
  | x :: xs => b (x :: ((x :: xs).map (g * ·))) -
      prism g (fun ys => b (x :: ys)) xs

def box (b : List G → R) : List G → R
  | [] => b [1]
  | g :: gs => box (prism g b) gs

private theorem prism_sub (g : G) (b c : List G → R) (xs : List G) :
    prism g (fun l => b l - c l) xs = prism g b xs - prism g c xs := by
  induction xs generalizing b c with
  | nil => simp [prism]
  | cons x xs ih =>
    rw [prism, prism, prism, ih (fun l => b (x :: l)) (fun l => c (x :: l))]
    ring

private theorem prism_neg (g : G) (b : List G → R) (xs : List G) :
    prism g (fun l => -b l) xs = -prism g b xs := by
  induction xs generalizing b with
  | nil => simp [prism]
  | cons x xs ih =>
    rw [prism, prism, ih (fun l => b (x :: l))]
    ring

private theorem box_neg (b : List G → R) (gs : List G) :
    box (fun l => -b l) gs = -box b gs := by
  induction gs generalizing b with
  | nil => simp [box]
  | cons g gs ih =>
    rw [box, box, ← ih]
    exact congrArg (fun f : List G → R => box f gs) (funext (prism_neg g b))

private theorem prism_linear {I : Type} (s : Finset I) (a : I → R)
    (b : I → List G → R) (g : G) (xs : List G) :
    prism g (fun l => ∑ i ∈ s, a i * b i l) xs = ∑ i ∈ s, a i * prism g (b i) xs := by
  induction xs generalizing b with
  | nil => simp [prism]
  | cons x xs ih =>
    rw [prism, ih (fun i l => b i (x :: l)), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [prism, mul_sub]

theorem box_linear {I : Type} (s : Finset I) (a : I → R)
    (b : I → List G → R) (gs : List G) :
    box (fun z => ∑ i ∈ s, a i * b i z) gs = ∑ i ∈ s, a i * box (b i) gs := by
  induction gs generalizing b with
  | nil => simp [box]
  | cons g gs ih =>
    simp only [box]
    rw [← ih (fun i => prism g (b i))]
    exact congrArg (fun f : List G → R => box f gs) (funext (prism_linear s a b g))

private theorem prism_congr (g : G) (xs : List G) (b c : List G → R)
    (h : ∀ l : List G, l.length = xs.length + 1 → b l = c l) :
    prism g b xs = prism g c xs := by
  induction xs generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    rw [prism, prism]
    apply congrArg₂ (· - ·)
    · apply h
      simp
    · apply ih
      intro l hl
      apply h
      simp [hl]

theorem box_congr (gs : List G) (b c : List G → R)
    (h : ∀ l : List G, l.length = gs.length + 1 → b l = c l) : box b gs = box c gs := by
  induction gs generalizing b c with
  | nil => exact h [1] rfl
  | cons g gs ih =>
    rw [box, box]
    apply ih
    intro l hl
    apply prism_congr
    intro t ht
    apply h
    simp [ht, hl]

private theorem prism_map (g h : G) (hc : Commute g h) (xs : List G) (b : List G → R) :
    prism g b (xs.map (h * ·)) = prism g (fun ys => b (ys.map (h * ·))) xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    have he : ((x :: xs).map (h * ·)).map (g * ·) =
        (((x :: xs).map (g * ·)).map (h * ·)) := by
      rw [List.map_map, List.map_map]
      apply congrArg (fun f : G → G => (x :: xs).map f)
      funext z
      change g * (h * z) = h * (g * z)
      rw [← mul_assoc, hc.eq, mul_assoc]
    rw [List.map_cons, prism, prism, ih]
    rw [List.map_cons] at he
    rw [he]
    rfl

private theorem cp_del_map (g : G) (b : List G → R) (xs : List G) :
    del (fun l => b (l.map (g * ·))) xs = del b (xs.map (g * ·)) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, del, del]
    exact congrArg (fun t => b (xs.map (g * ·)) - t) (ih (fun l => b (g * x :: l)))

omit [Group G] in
private theorem cp_del_sub (b c : List G → R) (xs : List G) :
    del (fun l => b l - c l) xs = del b xs - del c xs := by
  induction xs generalizing b c with
  | nil => simp [del]
  | cons x xs ih =>
    rw [del, del, del, ih (fun l => b (x :: l)) (fun l => c (x :: l))]
    ring

private theorem prism_id (g : G) (b : List G → R) (xs : List G) :
    prism g (del b) xs = b (xs.map (g * ·)) - b xs - del (prism g b) xs := by
  induction xs generalizing b with
  | nil => simp [del, prism]
  | cons x xs ih =>
    have h1 : (fun l => del b (x :: l)) =
        fun l => b l - del (fun t => b (x :: t)) l := by funext l; rw [del]
    have h2 : (fun l => prism g b (x :: l)) =
        fun l => b (x :: g * x :: l.map (g * ·)) - prism g (fun t => b (x :: t)) l := by
      funext l
      rw [prism, List.map_cons]
    rw [prism, h1, prism_sub, ih (fun t => b (x :: t)), del.eq_2 (prism g b) x xs, h2,
      cp_del_sub, cp_del_map g (fun t => b (x :: g * x :: t))]
    rw [List.map_cons, del, del]
    ring

theorem box_boundary (gs : List G) (hc : gs.Pairwise Commute)
    (b : List G → R)
    (hf : ∀ g ∈ gs, ∀ l : List G, l.length = gs.length → b (l.map (g * ·)) = b l)
    (hp : gs ≠ []) : box (del b) gs = 0 := by
  induction gs generalizing b with
  | nil => exact (hp rfl).elim
  | cons g gs ih =>
    obtain ⟨hcomm, htail⟩ := List.pairwise_cons.mp hc
    have he : box (prism g (del b)) gs = box (fun l => -del (prism g b) l) gs := by
      apply box_congr
      intro l hl
      rw [prism_id, hf g (by simp) l hl, sub_self, zero_sub]
    rw [box, he, box_neg]
    have hfix : ∀ h ∈ gs, ∀ l : List G, l.length = gs.length →
        prism g b (l.map (h * ·)) = prism g b l := by
      intro h hh l hl
      rw [prism_map g h (hcomm h hh)]
      apply prism_congr
      intro t ht
      exact hf h (by simp [hh]) t (by simp [ht, hl])
    by_cases hgs : gs = []
    · subst gs
      simp [box, del, prism]
    · rw [ih htail (prism g b) hfix hgs, neg_zero]

/-- Evaluate an integral linear combination of vertices. -/
def lin (f : V → R) : (V →₀ ℤ) →+ R :=
  Finsupp.liftAddHom (fun i => AddMonoidHom.mk' (fun k : ℤ => k • f i)
    (fun a b => add_smul a b (f i)))

theorem lin_single (f : V → R) (v : V) (k : ℤ) :
    lin f (Finsupp.single v k) = k • f v := by
  simp [lin]

theorem lin_zero (a : V →₀ ℤ) : lin (fun _ : V => (0 : R)) a = 0 := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add i k a _ _ ih => simp [lin_single, ih]

theorem lin_sub (f g : V → R) (a : V →₀ ℤ) :
    lin (fun v => f v - g v) a = lin f a - lin g a := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add i k a _ _ ih =>
    simp only [map_add, lin_single, smul_sub, ih]
    ring

/-- Extend a function of a list of vertices multilinearly along successive
increments in the free abelian group. -/
def cup (c : G → V →₀ ℤ) (F : List V → R) (x : G) : List G → R
  | [] => F []
  | y :: ys => lin (fun v => cup c (fun z => F (v :: z)) y ys) (c y - c x)

def cochain (c : G → V →₀ ℤ) (F : List V → R) : List G → R
  | [] => 0
  | x :: xs => cup c F x xs

omit [Group G] in
private theorem del_lin (B : V → List G → R) (a : V →₀ ℤ) (xs : List G) :
    del (fun ys => lin (fun i => B i ys) a) xs = lin (fun i => del (B i) xs) a := by
  induction xs generalizing B with
  | nil => simp only [del, lin_zero]
  | cons x xs ih =>
    rw [del, ih (fun i ys => B i (x :: ys))]
    simp only [del, lin_sub]

omit [Group G] in
private theorem del_cup (c : G → V →₀ ℤ) (F : List V → R) (x y : G) (xs : List G) :
    del (cup c F x) (y :: xs) = cup c F y xs := by
  induction xs generalizing F x y with
  | nil => simp [del, cup]
  | cons z zs ih =>
    rw [del]
    change cup c F x (z :: zs) -
      del (fun ys => lin (fun i => cup c (fun l => F (i :: l)) y ys) (c y - c x))
        (z :: zs) = cup c F y (z :: zs)
    rw [del_lin (fun i => cup c (fun l => F (i :: l)) y)]
    simp only [ih]
    rw [cup, cup, ← map_sub, sub_sub_sub_cancel_right]

omit [Group G] in
theorem cocycle (c : G → V →₀ ℤ) (F : List V → R) (xs : List G)
    (h : xs.length = n + 2) : del (cochain c F) xs = 0 := by
  match xs with
  | [] => simp at h
  | [x] => simp at h
  | x :: y :: ys =>
    rw [del]
    change cup c F y ys - del (cup c F x) (y :: ys) = 0
    rw [del_cup, sub_self]

omit [Group G] in
theorem cup_sub (c : G → V →₀ ℤ) (F H : List V → R) (x : G) (xs : List G) :
    cup c (fun l => F l - H l) x xs = cup c F x xs - cup c H x xs := by
  induction xs generalizing F H x with
  | nil => rfl
  | cons y ys ih =>
    rw [cup, cup, cup, ← lin_sub]
    congr 2
    funext v
    exact ih (fun l => F (v :: l)) (fun l => H (v :: l)) y

theorem cup_translate (c : G → V →₀ ℤ) (g : G) (e : V →₀ ℤ)
    (he : ∀ a, c (g * a) = e + c a) (F : List V → R) (x : G) (xs : List G) :
    cup c F (g * x) (xs.map (g * ·)) = cup c F x xs := by
  induction xs generalizing F x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, cup, he, add_sub_add_left_eq_sub, ih]

/-- Insert one vertex into every position, with alternating signs. -/
def alternatingInsert (v : V) (F : List V → R) : List V → R
  | [] => F [v]
  | x :: xs => F (v :: x :: xs) -
      alternatingInsert v (fun l => F (x :: l)) xs

def alternating (F : List V → R) : List V → R
  | [] => F []
  | v :: vs => alternating (alternatingInsert v F) vs

private theorem prism_lin (g : G) (B : V → List G → R) (a : V →₀ ℤ) (xs : List G) :
    prism g (fun ys => lin (fun i => B i ys) a) xs =
      lin (fun i => prism g (B i) xs) a := by
  induction xs generalizing B with
  | nil => simp only [prism, lin_zero]
  | cons x xs ih =>
    rw [prism, ih (fun i ys => B i (x :: ys))]
    simp only [prism, lin_sub]

private theorem prism_cup_aux (g : G) (c : G → V →₀ ℤ) (F : List V → R)
    (a x : G) (xs : List G) :
    prism g (cup c F a) (x :: xs) =
      lin (fun i => prism g (cochain c (fun l => F (i :: l))) (x :: xs)) (c x - c a) := by
  rw [prism]
  change lin (fun i => cup c (fun z => F (i :: z)) x ((x :: xs).map (g * ·))) (c x - c a) -
    prism g (fun ys => lin (fun i => cup c (fun z => F (i :: z)) x ys) (c x - c a)) xs = _
  rw [prism_lin g (fun i => cup c (fun z => F (i :: z)) x)]
  simp only [prism, cochain, lin_sub]

/-- A prism in a direction with constant increment acts by signed insertion. -/
private theorem prism_cochain (c : G → V →₀ ℤ) (j : V → G)
    (hj : ∀ v a, c (j v * a) = Finsupp.single v 1 + c a) (v : V)
    (F : List V → R) (xs : List G) :
    prism (j v) (cochain c F) xs = cochain c (alternatingInsert v F) xs := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    rw [prism]
    change cup c F x (j v * x :: xs.map (j v * ·)) -
      prism (j v) (cup c F x) xs = cup c (alternatingInsert v F) x xs
    rw [cup, hj v x, add_sub_cancel_right, lin_single, one_smul,
      cup_translate c (j v) _ (hj v)]
    cases xs with
    | nil => simp [prism, cup, alternatingInsert]
    | cons y ys =>
      rw [prism_cup_aux]
      simp only [ih, cochain, cup]
      rw [← lin_sub]
      congr 2
      funext w
      rw [← cup_sub]
      simp only [alternatingInsert]

theorem box_cup (c : G → V →₀ ℤ) (j : V → G)
    (hj : ∀ v a, c (j v * a) = Finsupp.single v 1 + c a)
    (F : List V → R) (vs : List V) :
    box (cochain c F) (vs.map j) = alternating F vs := by
  induction vs generalizing F with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, box, funext (prism_cochain c j hj v F), ih, alternating]

private theorem insert_support (v : V) (F : List V → R) (l : List V)
    (h : alternatingInsert v F l ≠ 0) :
    ∃ u w : List V, l = u ++ w ∧ F (u ++ v :: w) ≠ 0 := by
  induction l generalizing F with
  | nil => exact ⟨[], [], rfl, h⟩
  | cons x xs ih =>
    by_cases h₀ : F (v :: x :: xs) = 0
    · rw [alternatingInsert, h₀, zero_sub, neg_ne_zero] at h
      obtain ⟨u, w, hw, hn⟩ := ih (fun l => F (x :: l)) h
      exact ⟨x :: u, w, by rw [hw, List.cons_append], hn⟩
    · exact ⟨[], x :: xs, rfl, h₀⟩

private theorem delete_sublist (v : V) (u w : List V) :
    List.Sublist (u ++ w) (u ++ v :: w) := by
  induction u with
  | nil => exact List.Sublist.cons _ (.refl _)
  | cons x xs ih => exact List.Sublist.cons_cons x ih

/-- For a function supported on strictly sorted lists only the unchanged
ordering contributes to the alternation of a strictly sorted list. -/
theorem alternating_sorted {r : V → V → Prop} (ha : ∀ x y, r x y → ¬ r y x)
    (F : List V → R) (hf : ∀ l, F l ≠ 0 → l.Pairwise r) (vs : List V)
    (hs : vs.Pairwise r) : alternating F vs = F vs := by
  induction vs generalizing F with
  | nil => rfl
  | cons v vs ih =>
    rw [alternating]
    have hst : ∀ l, alternatingInsert v F l ≠ 0 → l.Pairwise r := by
      intro l hl
      obtain ⟨u, w, rfl, hn⟩ := insert_support v F l hl
      exact (hf _ hn).sublist (delete_sublist v u w)
    rw [ih (alternatingInsert v F) hst (List.pairwise_cons.mp hs).2]
    cases vs with
    | nil => rfl
    | cons x xs =>
      have hz : alternatingInsert v (fun l => F (x :: l)) xs = 0 := by
        by_contra hn
        obtain ⟨u, w, _, hw⟩ := insert_support v (fun l => F (x :: l)) xs hn
        exact ha v x ((List.pairwise_cons.mp hs).1 x (by simp))
          ((List.pairwise_cons.mp (hf _ hw)).1 v (by simp))
      rw [alternatingInsert, hz, sub_zero]

private theorem lin_transport (e : V ≃ V) (u : V →₀ ℤ) (F : V → R) :
    lin F (Finsupp.domCongr e u) = lin (F ∘ e) u := by
  induction u using Finsupp.induction with
  | zero => simp
  | single_add x k u _ _ ih =>
    rw [map_add,map_add,ih,map_add,Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_single,lin_single,lin_single]
    rfl

private theorem cup_transport {G : Type} [Monoid G] (c : G → V →₀ ℤ) (g : G) (e : V ≃ V)
    (hg : ∀ a, c (g*a) = c g + Finsupp.domCongr e (c a))
    (F : List V → R) (x : G) (xs : List G) :
    cup c F (g*x) (xs.map (g * ·)) = cup c (fun l => F (l.map e)) x xs := by
  induction xs generalizing F x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,cup,cup,hg,hg,add_sub_add_left_eq_sub,←map_sub,lin_transport]
    apply congrArg (fun a => lin a (c y - c x))
    funext i
    exact ih (fun l => F (e i :: l)) y

/-- The iterated prism evaluates the cochain of a sorted orbit as a
Kronecker delta on the test cycles. -/
private theorem independent (R : Type) [CommRing R] (n : ℕ) (hn : n ≠ 0)
    (c : G → V →₀ ℤ) (j : V → G)
    (hj : ∀ v a, c (j v*a) = Finsupp.single v 1 + c a)
    (vs : ℕ → List V) (hlen : ∀ i, (vs i).length = n)
    (hc : ∀ i, ((vs i).map j).Pairwise Commute)
    (r : V → V → Prop) (ha : ∀ x y, r x y → ¬ r y x)
    (hs : ∀ i, (vs i).Pairwise r) (F : ℕ → List V → R)
    (hf : ∀ i l, F i l ≠ 0 → l.Pairwise r)
    (he : ∀ i k, F i (vs k) = if i = k then 1 else 0)
    (ht : ∀ g : G, ∃ e : V ≃ V,
      (∀ a, c (g*a) = c g + Finsupp.domCongr e (c a)) ∧
      ∀ i l, F i (l.map e) = F i l) :
    IndependentClasses G R n := by
  let z (i : ℕ) := cochain c (F i)
  refine ⟨z,fun i => ⟨?_,cocycle c (F i)⟩,?_⟩
  · intro g l hl
    obtain ⟨e,hg,he'⟩ := ht g
    cases l with
    | nil => rfl
    | cons x xs =>
      change cup c (F i) (g*x) (xs.map (g * ·)) = cup c (F i) x xs
      rw [cup_transport c g e hg,show (fun l => F i (l.map e)) = F i from funext (he' i)]
  · intro s a b hb h k hk
    let gs := (vs k).map j
    have hgs : gs.length = n := by simp [gs,hlen]
    have heval (i : ℕ) : box (z i) gs = if i = k then 1 else 0 := by
      unfold z gs
      rw [box_cup c j hj,alternating_sorted ha _ (hf i) _ (hs k),he]
    have hc' : box (fun l => ∑ i ∈ s, a i * z i l) gs = box (del b) gs :=
      box_congr _ _ _ (fun l hl => h l (by rwa [hgs] at hl))
    have hb' : box (del b) gs = 0 :=
      box_boundary gs (hc k) b (fun g _ l hl => hb g l (hl.trans hgs))
        (fun h0 => hn (by rw [←hgs,h0];rfl))
    rw [box_linear,hb'] at hc'
    simpa [heval,hk] using hc'

section Graph
variable (L : GraphAction H V) (K : Subgroup H)

private def expon : RAAG L →* Multiplicative (V →₀ ℤ) :=
  PresentedGroup.toGroup (f:=fun v => Multiplicative.ofAdd (Finsupp.single v (1:ℤ))) (by
    rintro _ ⟨a,b,_,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    rw [mul_comm (Multiplicative.ofAdd (Finsupp.single a (1 : ℤ))) _,mul_inv_cancel_right,
      mul_inv_cancel])

private theorem expon_letter (v : V) :
    expon L (letter L v) = Multiplicative.ofAdd (Finsupp.single v 1) :=
  PresentedGroup.toGroup.of _

private def reindex (g : H) : V ≃ V where
  toFun := L.act g
  invFun := L.act g⁻¹
  left_inv v := by rw [←L.mul,inv_mul_cancel,L.one]
  right_inv v := by rw [←L.mul,mul_inv_cancel,L.one]

private theorem expon_act (g : H) (a : RAAG L) :
    expon L (artinAction L g a) =
      Multiplicative.ofAdd (Finsupp.domCongr (reindex L g) (expon L a).toAdd) := by
  let p := AddEquiv.toMultiplicative (Finsupp.domCongr (M:=ℤ) (reindex L g))
  have e : (expon L).comp (permute L g) = p.toMonoidHom.comp (expon L) := by
    apply PresentedGroup.ext
    intro v
    change expon L (permute L g (letter L v)) = p (expon L (letter L v))
    rw [perm_letter,expon_letter,expon_letter]
    apply congrArg Multiplicative.ofAdd
    change Finsupp.single _ 1 =
      Finsupp.domCongr (reindex L g) (Finsupp.single v 1)
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
    rfl
  exact DFunLike.congr_fun e a

private def cross (g : preimageGroup L K) : V →₀ ℤ := (expon L g.val.left).toAdd
private def vertex (v : V) : preimageGroup L K := ⟨⟨letter L v,1⟩,K.one_mem⟩

private theorem cross_eq (g a : preimageGroup L K) :
    cross L K (g*a) = cross L K g +
      Finsupp.domCongr (reindex L g.val.right) (cross L K a) := by
  change (expon L (g.val.left * artinAction L g.val.right a.val.left)).toAdd = _
  rw [map_mul,toAdd_mul,expon_act]
  rfl

private theorem cross_vertex (v : V) (a : preimageGroup L K) :
    cross L K (vertex L K v*a) = Finsupp.single v 1 + cross L K a := by
  rw [cross_eq]
  have e : reindex L (vertex L K v).val.right = Equiv.refl _ := Equiv.ext L.one
  rw [e,Finsupp.domCongr_refl]
  change (expon L (letter L v)).toAdd + _ = _
  rw [expon_letter]
  rfl

private theorem commute_vertex (a b : V) (h : L.edge a b) :
    Commute (vertex L K a) (vertex L K b) := by
  apply Subtype.ext
  change (SemidirectProduct.inl : RAAG L →* ProductGroup L) (letter L a) *
    SemidirectProduct.inl (letter L b) =
    SemidirectProduct.inl (letter L b) * SemidirectProduct.inl (letter L a)
  rw [← map_mul,←map_mul]
  exact congrArg _ (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (commute_letter L h)))

theorem orbit_classes (R : Type) [CommRing R] (n : ℕ) (hn : n ≠ 0)
    (r : V → V → Prop) (ha : ∀ x y, r x y → ¬ r y x)
    (hr : ∀ g ∈ K, ∀ x y, r x y → r (L.act g x) (L.act g y))
    (vs : ℕ → Cliques L n)
    (hs : ∀ i, ∀ a b, a < b → r ((vs i).val a) ((vs i).val b))
    (ne : ∀ i j, Related L K (vs i) (vs j) → i = j) :
    IndependentClasses (preimageGroup L K) R n := by
  classical
  let l (i : ℕ) := List.ofFn (vs i).val
  let P (i : ℕ) (xs : List V) := ∃ g ∈ K, (l i).map (L.act g) = xs
  let flag (i : ℕ) (xs : List V) : R := if P i xs then 1 else 0
  have hsort (i : ℕ) : (l i).Pairwise r := List.pairwise_ofFn.mpr (fun a b => hs i a b)
  refine independent R n hn (cross L K) (vertex L K) (cross_vertex L K) l (by simp [l])
    ?_ r ha hsort flag ?_ ?_ ?_
  · intro i
    rw [List.pairwise_map]
    apply List.pairwise_ofFn.mpr
    intro a b hab
    exact commute_vertex L K _ _ ((vs i).property a b hab.ne)
  · intro i xs h
    have hP : P i xs := by
      by_contra hnP
      exact h (ite_eq_right hnP)
    obtain ⟨g,hg,rfl⟩ := hP
    exact (hsort i).map (L.act g) (hr g hg)
  · intro i j
    have hP : P i (l j) ↔ i = j := by
      constructor
      · rintro ⟨g,hg,h⟩
        dsimp only [l] at h
        rw [List.map_ofFn, List.ofFn_inj] at h
        exact ne i j ⟨g, hg, fun a => congrFun h a⟩
      · rintro rfl
        refine ⟨1, K.one_mem, ?_⟩
        rw [show L.act 1 = id from funext L.one, List.map_id]
    simp only [flag, hP]
  · intro g
    let h := g.val.right
    have hh : h ∈ K := g.property
    refine ⟨reindex L h, cross_eq L K g, ?_⟩
    intro i xs
    have hP : P i (xs.map (reindex L h)) ↔ P i xs := by
      change P i (xs.map (L.act h)) ↔ P i xs
      constructor
      · rintro ⟨a,ha,he⟩
        refine ⟨h⁻¹*a,K.mul_mem (K.inv_mem hh) ha,?_⟩
        rw [show L.act (h⁻¹ * a) = L.act h⁻¹ ∘ L.act a from funext (L.mul _ _),
          ← List.map_map, he, List.map_map,
          show L.act h⁻¹ ∘ L.act h = id from funext (fun v => by
            change L.act h⁻¹ (L.act h v) = v
            rw [← L.mul, inv_mul_cancel, L.one]), List.map_id]
      · rintro ⟨a,ha,he⟩
        refine ⟨h*a,K.mul_mem hh ha,?_⟩
        rw [show L.act (h * a) = L.act h ∘ L.act a from funext (L.mul _ _),
          ← List.map_map, he]
    simp only [flag, hP]

end Graph

private theorem cycleSorted (X : Type) [LinearOrder X] [Infinite X]
    (v : Vec d) (j : Fin d) (hj : 0 < v j) (hv : weight v = n+1) :
    ∃ p : Pattern X d (n+1), ClosedEdges p.x p.y univ ∧ signature p.c univ = v ∧ StrictMono p.x := by
  obtain ⟨c,hc,hend,hs⟩ := word j v hj hv
  obtain ⟨s,hcard⟩ := Infinite.exists_subset_card_eq X (n+1)
  let x := s.orderEmbOfFin hcard
  let y := fun i => x (finRotate _ i)
  have hclose : ∀ i, y i ≤ x i → i = Fin.last n := by
    rintro ⟨k,hk⟩ hle
    by_cases h : k < n
    · have e := finRotate_of_lt h
      simp only [y,e] at hle
      exact False.elim ((x.strictMono (show (⟨k,hk⟩ : Fin (n+1)) < ⟨k+1, by omega⟩
        from Nat.lt_succ_self _)).not_ge hle)
    · apply Fin.ext
      simp only [Fin.val_last]
      omega
  refine ⟨⟨j,x,y,c,x.injective,x.injective.comp (finRotate _).injective,hc,
    fun i hi => (congrArg c (hclose i hi)).trans hend,
    fun i k hi hk => (hclose i hi).trans (hclose k hk).symm⟩, ?_,hs,x.strictMono⟩
  change univ.image x = univ.image y
  ext a
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(finRotate _).symm i, by simp [y]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨finRotate _ i, rfl⟩

private theorem sorted_separation (A : OrderAction U X) (D : AddSubgroup (Vec d))
    (p : Pattern X d (n+1)) (hc : ClosedEdges p.x p.y univ)
    (hD : ∀ z ∈ D, pair (signature p.c univ) z = 0) :
    ∃ a : ℕ → Cliques (arrows A d) (n+1),
      (∀ i, ∀ r, ((a i).val r).x = p.x r) ∧
      ∀ i j, Related (arrows A d) (over A D) (a i) (a j) → i = j := by
  let a (t : ℕ) : Config X d (n+1) := (p, fun i => if i = 0 then (t : ℤ) else 0)
  refine ⟨fun i => listClique A (a i), fun _ _ => rfl, ?_⟩
  intro i j he
  obtain ⟨_,_,_,_,_,_,u,z,hz,h⟩ := (move_related A D (a i) (a j)).mpr ⟨rfl,he⟩
  have hh := sum_congr (s₁ := univ) rfl (fun r _ => h r)
  dsimp only [a] at hh
  rw [sum_add_distrib, sum_add_distrib, ← pairSum, hD z hz,
    telescope p.tails p.heads hc u] at hh
  simpa using hh.symm

/-- Every nonzero vector annihilating D gives a cohomological obstruction. -/
theorem lattice_classes [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (D : AddSubgroup (Vec d))
    (v : Vec d) (hv : v ≠ 0) (hD : ∀ z ∈ D, pair v z = 0) :
    IndependentClasses (preimageGroup (arrows A d) (over A D)) R (weight v) := by
  have aux (w : Vec d) (j : Fin d) (hj : 0 < w j) (hw : weight w = weight v)
      (hz : ∀ z ∈ D, pair w z = 0) :
      IndependentClasses (preimageGroup (arrows A d) (over A D)) R (weight v) := by
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (weight_pos v hv).ne'
    obtain ⟨p,hp,hp',hs⟩ := cycleSorted X w j hj (hw.trans he)
    obtain ⟨a,ha,ne⟩ := sorted_separation A D p hp (by rw [hp'];exact hz)
    rw [he]
    apply orbit_classes (arrows A d) (over A D) R (n+1) (Nat.succ_ne_zero _)
      (fun x y => x.x < y.x) (fun _ _ h => h.not_gt)
      (fun g _ _ _ h => (A.go g.1.right).strictMono h) a _ ne
    intro i l k h
    rw [ha,ha]
    exact hs h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  rcases lt_or_gt_of_ne hj with hn|hn
  · refine aux (-v) j (by simpa) (by simp [weight]) ?_
    intro z hz
    simp [pair,Finset.sum_neg_distrib] at hD ⊢
    exact hD z hz
  · exact aux v j hn rfl hD

/-- The character kernel has infinite cohomological rank at the threshold. -/
theorem kernel_classes [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v) :
    IndependentClasses (character A v).ker R (weight v) := by
  have hne : v ≠ 0 := by
    rintro rfl
    obtain ⟨z,hz⟩ := hv
    simp [pair] at hz
  have he : (character A v).ker = preimageGroup (arrows A d) (over A (perp v)) := by
    ext; rfl
  rw [he]
  exact lattice_classes A R (perp v) v hne (fun _ hz => hz)

/-- All positive degrees in one group, with arbitrary nontrivial coefficients. -/
theorem all_degrees (n : ℕ) :
    Surjective (character DyadicAction.action (slope n)) ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        IndependentClasses (character DyadicAction.action (slope n)).ker R (n+1) := by
  let : Infinite DyadicAction.Points := DyadicAction.infinite_points
  refine ⟨(DyadicAction.concrete_orbits n).1,fun R _ _ => ?_⟩
  have hv : Primitive (slope n) := ⟨step (1,false),by simp [pair,step,slope]⟩
  have hw : weight (slope n) = n+1 := by simp [weight,Fin.sum_univ_two,slope]
  exact hw ▸ kernel_classes DyadicAction.action R (slope n) hv
end Bar

namespace Resolution

/-- Free R[G]-module of rank k, displayed as an R-module with a G-action. -/
abbrev Free (G R : Type) [CommRing R] (k : ℕ) := (G × Fin k) →₀ R

variable {G R M : Type} [Monoid G] [CommRing R] [AddCommGroup M] [Module R M]

/-- Left translation on the free module. -/
def act {k : ℕ} (g : G) : Free G R k →ₗ[R] Free G R k :=
  Finsupp.lmapDomain R R fun i => (g * i.1, i.2)

/-- One stage of a finite free resolution. -/
structure Cover (ρ : G → M →ₗ[R] M) where
  rank : ℕ
  proj : Free G R rank →ₗ[R] M
  onto : Surjective proj
  equiv : ∀ g x, proj (act g x) = ρ g (proj x)

variable {ρ : G → M →ₗ[R] M}

/-- G acts on the next syzygy by restriction. -/
def kerAct (p : Cover ρ) (g : G) : p.proj.ker →ₗ[R] p.proj.ker :=
  (act g).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [p.equiv, hx, map_zero]

/-- Finite free modules in degrees zero through n, exact below degree n. -/
def finiteRes (G R : Type) [Monoid G] [CommRing R] :
    ℕ → (M : Type) → [AddCommGroup M] → [Module R M] → (G → M →ₗ[R] M) → Prop
  | 0, _, _, _, ρ => Nonempty (Cover ρ)
  | n+1, _, _, _, ρ => ∃ p : Cover ρ, finiteRes G R n p.proj.ker (kerAct p)

/-- Type FP over R via a partial finite free resolution of the trivial module. -/
def TypeFP (G R : Type) [Monoid G] [CommRing R] (n : ℕ) : Prop :=
  finiteRes G R n R fun _ => LinearMap.id

private structure Frame (K G : Type) [Group K] [Monoid G] where
  inc : K →* G
  back : G → K
  equiv : ∀ g x, back (inc g * x) = g * back x

variable {K : Type} [Group K]
open Filter

private theorem act_single {k : ℕ} (g : G) (i : G × Fin k) (a : R) :
    act g (Finsupp.single i a) = Finsupp.single (g * i.1, i.2) a := by
  rw [act, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem act_mul {k : ℕ} (g h : G) (u : Free G R k) :
    act (g*h) u = act g (act h u) := by
  have e : (act (R:=R) (k:=k) (g*h)) = (act g).comp (act h) := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply, act_single, mul_assoc]
  exact DFunLike.congr_fun e u

private theorem act_one {k : ℕ} (u : Free G R k) : act (1 : G) u = u := by
  have e : (act (R:=R) (k:=k) (1 : G)) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [act_single, one_mul, Prod.mk.eta, LinearMap.id_apply]
  exact DFunLike.congr_fun e u

omit [Monoid G] in
private theorem free_ext {k : ℕ} {f h : Free G R k →ₗ[R] R}
    (e : ∀ i, f (Finsupp.single i 1) = h (Finsupp.single i 1)) : f = h := by
  apply Finsupp.lhom_ext
  intro i a
  have aux : Finsupp.single i a = a • Finsupp.single i (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [aux, map_smul, map_smul, e]

private abbrev Cochain (G R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :=
  List G → M →ₗ[R] R

private def δ (b : Cochain G R M) : Cochain G R M
  | [] => 0
  | x :: xs => b xs - δ (fun ys => b (x :: ys)) xs

/-- A family eventually vanishes uniformly on all positive translates of
each fixed tuple and coefficient. -/
private def Escapes (ρ : G → M →ₗ[R] M) (z : ℕ → Cochain G R M) : Prop :=
  ∀ (l : List G) (x : M), ∀ᶠ i in atTop, ∀ g, z i (l.map (g * ·)) (ρ g x) = 0

private def Invariant (f : Frame K G) (ρ : G → M →ₗ[R] M) (b : Cochain G R M) (r : ℕ) : Prop :=
  ∀ g l, l.length = r → ∀ x, b (l.map (f.inc g * ·)) (ρ (f.inc g) x) = b l x

private def Rich (f : Frame K G) (ρ : G → M →ₗ[R] M) (n : ℕ) : Prop :=
  ∃ z : ℕ → Cochain G R M, (Surjective f.inc ∨ Escapes ρ z) ∧
    (∀ i, Invariant f ρ (z i) (n+1) ∧ ∀ l, l.length = n+2 → δ (z i) l = 0) ∧
    ∀ (s : Finset ℕ) (a : ℕ → R) (b : Cochain G R M), Invariant f ρ b n →
      (n = 0 → b = 0) →
      (∀ l : List G, l.length = n+1 → ∀ x, ∑ i ∈ s, a i * z i l x = δ b l x) →
      ∀ i ∈ s, a i = 0

section Differential
omit [Monoid G]

private theorem δ_eval (b : Cochain G R M) (l : List G) (x : M) :
    δ b l x = Bar.del (fun t => b t x) l := by
  induction l generalizing b with
  | nil => rfl
  | cons g l ih => rw [δ, Bar.del, LinearMap.sub_apply, ih]

private theorem δ_sub (b c : Cochain G R M) (l : List G) :
    δ (fun t => b t - c t) l = δ b l - δ c l := by
  induction l generalizing b c with
  | nil => simp [δ]
  | cons g l ih =>
    rw [δ, δ, δ, ih (fun t => b (g :: t)) (fun t => c (g :: t))]
    abel

private theorem δ_sq (b : Cochain G R M) (l : List G) : δ (δ b) l = 0 := by
  induction l generalizing b with
  | nil => rfl
  | cons g l ih =>
    rw [δ]
    simp only [δ, δ_sub, ih, sub_zero, sub_self]

private theorem δ_linear (s : Finset ℕ) (a : ℕ → R) (b : ℕ → Cochain G R M)
    (l : List G) : δ (fun t => ∑ i ∈ s, a i • b i t) l =
      ∑ i ∈ s, a i • δ (b i) l := by
  induction l generalizing b with
  | nil => simp [δ]
  | cons g l ih =>
    rw [δ, ih (fun i t => b i (g :: t))]
    simp only [δ, smul_sub, sum_sub_distrib]

private theorem del_mul (r : R) (b : List G → R) (l : List G) :
    Bar.del (fun t => r * b t) l = r * Bar.del b l := by
  induction l generalizing b with
  | nil => simp [Bar.del]
  | cons g l ih =>
    rw [Bar.del, Bar.del, ih (fun t => b (g :: t)), mul_sub]

private theorem del_map {T : Type} (b : List T → R) (c : List G → R) (f : G → T) (l : List G)
    (e : ∀ t : List G, t.length + 1 = l.length → b (t.map f) = c t) :
    Bar.del b (l.map f) = Bar.del c l := by
  induction l generalizing b c with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, Bar.del, Bar.del, e l rfl]
    congr 1
    apply ih
    intro t ht
    exact e (g::t) (by simp [ht])

end Differential

private theorem δ_inv {f : Frame K G} {b : Cochain G R M} (h : Invariant f ρ b n) :
    Invariant f ρ (δ b) (n+1) := by
  intro g l hl x
  rw [δ_eval, δ_eval]
  exact del_map _ _ _ _ fun t ht => h g t (by omega) x

section Groups
variable {J : Type} [Group J]

private def fullFrame (J : Type) [Group J] : Frame J J := ⟨MonoidHom.id J, id, fun _ _ => rfl⟩

private theorem rich_of_classes (h : Bar.IndependentClasses J R n) :
    Rich (fullFrame J) (fun _ : J => (LinearMap.id : R →ₗ[R] R)) n := by
  obtain ⟨z, hz, hind⟩ := h
  refine ⟨fun i l => LinearMap.toSpanSingleton R R (z i l), Or.inl (fun x => ⟨x,rfl⟩), ?_, ?_⟩
  · intro i
    constructor
    · intro g l hl x
      dsimp only [fullFrame, MonoidHom.id_apply]
      rw [(hz i).1 g l hl]
      rfl
    · intro l hl
      apply LinearMap.ext
      intro x
      rw [δ_eval]
      change Bar.del (fun t => x * z i t) l = 0
      rw [del_mul, (hz i).2 l hl, mul_zero]
  · intro s a b hb _ e
    refine hind s a (fun l => b l 1) (fun g l hl => hb g l hl 1) ?_
    intro l hl
    simpa only [δ_eval, LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using e l hl 1
end Groups

/-- Degree zero is detected by the finite set of free generators. In the
monoid case even their entire translates eventually vanish. -/
private theorem rich_zero {f : Frame K G} [Nontrivial R] (h : Rich f ρ 0) (p : Cover ρ) : False := by
  obtain ⟨z, ctrl, hz, hind⟩ := h
  have same (i : ℕ) (g : G) : z i [g] = z i [1] := by
    have e := (hz i).2 [1,g] rfl
    simpa only [δ, sub_zero, sub_eq_zero] using e
  have done (s : Finset ℕ) (a : ℕ → R)
      (comb : (∑ i ∈ s, a i • (z i [1]).comp p.proj) = 0) : ∀ i ∈ s, a i = 0 := by
    refine hind s a 0 (by intro _ _ _ _; rfl) (fun _ => rfl) ?_
    rintro (_ | ⟨g, _ | ⟨j, l⟩⟩) hl x
    · contradiction
    · obtain ⟨u, rfl⟩ := p.onto x
      simpa only [same, δ, Pi.zero_apply, sub_zero, LinearMap.zero_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul] using DFunLike.congr_fun comb u
    · simp at hl
  rcases ctrl with onto|esc
  case inr =>
    have ev : ∀ᶠ i in atTop, ∀ j : Fin p.rank, ∀ g : G,
        z i [1] (p.proj (Finsupp.single (g,j) 1)) = 0 := by
      rw [eventually_all]
      intro j
      filter_upwards [esc [1] (p.proj (Finsupp.single (1,j) 1))] with i hi g
      have e := hi g
      rw [← p.equiv, act_single, List.map_cons, List.map_nil, mul_one, same] at e
      exact e
    obtain ⟨i,hi⟩ := ev.exists
    have ee : (z i [1]).comp p.proj = 0 := by
      apply free_ext
      rintro ⟨g,j⟩
      exact hi j g
    have he := done {i} (fun _ => 1) (by simp [ee]) i (by simp)
    exact one_ne_zero he
  let v : ℕ → Fin p.rank → R := fun i j => z i [1] (p.proj (Finsupp.single (1,j) 1))
  apply Module.Finite.not_linearIndependent_of_infinite (R:=R) v
  rw [linearIndependent_iff']
  intro s a e
  have gen (j : Fin p.rank) : ∑ i ∈ s, a i * v i j = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun e j
  have aux (i : ℕ) (g : G) (j : Fin p.rank) :
      z i [1] (p.proj (Finsupp.single (g,j) 1)) = v i j := by
    obtain ⟨u, rfl⟩ := onto g
    have ee := (hz i).1 u [1] rfl (p.proj (Finsupp.single (1,j) 1))
    rw [← p.equiv, act_single, List.map_cons, List.map_nil, mul_one, same] at ee
    exact ee
  have comb : (∑ i ∈ s, a i • (z i [1]).comp p.proj) = 0 := by
    apply free_ext
    rintro ⟨g, j⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, aux,
      smul_eq_mul, gen, LinearMap.zero_apply]
  exact done s a comb

variable (p : Cover ρ)

/-- Use the first coordinate of each basis element as a cone vertex. -/
private def cone (z : Cochain G R M) : Cochain G R (Free G R p.rank) :=
  fun l => Finsupp.linearCombination R (fun i : G × Fin p.rank =>
    z (i.1 :: l) (p.proj (Finsupp.single i 1)))

private theorem cone_single (z : Cochain G R M) (l : List G) (i : G × Fin p.rank) :
    cone p z l (Finsupp.single i 1) = z (i.1 :: l) (p.proj (Finsupp.single i 1)) := by
  rw [cone, Finsupp.linearCombination_single, one_smul]

private theorem cone_inv {f : Frame K G} {z : Cochain G R M} (hz : Invariant f ρ z (n+1)) :
    Invariant f (act (R:=R)) (cone p z) n := by
  intro g l hl x
  suffices (cone p z (l.map (f.inc g * ·))).comp (act (f.inc g)) = cone p z l from
    DFunLike.congr_fun this x
  apply free_ext
  intro i
  rw [LinearMap.comp_apply, act_single, cone_single, cone_single]
  have e := hz g (i.1 :: l) (by simp [hl]) (p.proj (Finsupp.single i 1))
  rw [← p.equiv, act_single] at e
  exact e

private theorem cone_boundary {z : Cochain G R M} (l : List G)
    (hz : ∀ g : G, δ z (g::l) = 0) : δ (cone p z) l = (z l).comp p.proj := by
  apply free_ext
  intro i
  have e := hz i.1
  rw [δ, sub_eq_zero] at e
  rw [δ_eval, LinearMap.comp_apply, e, δ_eval]
  simp only [cone_single]

private def nextClass (z : Cochain G R M) : Cochain G R p.proj.ker :=
  fun l => (cone p z l).comp p.proj.ker.subtype

private theorem next_closed {f : Frame K G} {z : Cochain G R M}
    (hz : Invariant f ρ z (n+1+1) ∧ ∀ l, l.length = n+1+2 → δ z l = 0) :
    Invariant f (kerAct p) (nextClass p z) (n+1) ∧
    ∀ l, l.length = n+2 → δ (nextClass p z) l = 0 := by
  constructor
  · intro g l hl x
    exact cone_inv p hz.1 g l hl x.val
  · intro l hl
    apply LinearMap.ext
    intro x
    rw [δ_eval]
    change Bar.del (fun t => cone p z t x.val) l = 0
    rw [← δ_eval, cone_boundary p l (fun g => hz.2 _ (by simp [hl])),
      LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero]

private theorem escapes_next {z : ℕ → Cochain G R M} (h : Escapes ρ z) :
    Escapes (M:=p.proj.ker) (kerAct p) (fun i => nextClass p (z i)) := by
  intro l x
  change ∀ᶠ i in atTop, ∀ g, cone p (z i) (l.map (g * ·)) (act g x.val) = 0
  generalize x.val = u
  induction u using Finsupp.induction with
  | zero => exact Eventually.of_forall (by simp)
  | single_add j a u _ _ ih =>
    filter_upwards [h (j.1 :: l) (p.proj (Finsupp.single j 1)), ih] with i hi hu g
    have e := hi g
    rw [List.map_cons, ← p.equiv, act_single] at e
    rw [map_add, map_add, hu g, add_zero, act_single, cone,
      Finsupp.linearCombination_single, e, smul_zero]

variable (q : Free G R p.rank →ₗ[R] p.proj.ker)

/-- Extend a cochain on the kernel. Conjugating the linear retraction by
the first vertex restores equivariance. In arity zero we only extend zero. -/
private def prolong (f : Frame K G) (b : Cochain G R p.proj.ker) : Cochain G R (Free G R p.rank)
  | [] => 0
  | g :: l => (b (g::l)).comp ((kerAct p (f.inc (f.back g))).comp (q.comp (act (f.inc (f.back g)⁻¹))))

private theorem prolong_inv {f : Frame K G} {b : Cochain G R p.proj.ker}
    (hb : Invariant f (kerAct p) b n) : Invariant f act (prolong p q f b) n := by
  intro g l hl u
  cases l with
  | nil => rfl
  | cons h t =>
    have e := hb g (h::t) hl (kerAct p (f.inc (f.back h)) (q (act (f.inc (f.back h)⁻¹) u)))
    rw [List.map_cons, prolong, prolong]
    simp only [LinearMap.comp_apply, f.equiv, mul_inv_rev, ← act_mul, ← map_mul, mul_assoc,
      inv_mul_cancel, mul_one]
    refine Eq.trans ?_ e
    rw [List.map_cons]
    congr 1
    apply Subtype.ext
    rw [map_mul]
    exact act_mul _ _ _

private theorem prolong_on_ker {f : Frame K G} (hq : q.comp p.proj.ker.subtype = LinearMap.id)
    {b : Cochain G R p.proj.ker} (hb : n = 0 → b = 0)
    (l : List G) (hl : l.length = n) (x : p.proj.ker) :
    prolong p q f b l x.val = b l x := by
  cases l with
  | nil => rw [hb hl.symm]; rfl
  | cons g t =>
    have e : q (act (f.inc (f.back g)⁻¹) x.val) = kerAct p (f.inc (f.back g)⁻¹) x :=
      DFunLike.congr_fun hq (kerAct p (f.inc (f.back g)⁻¹) x)
    rw [prolong, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, e]
    congr 1
    apply Subtype.ext
    change act (f.inc (f.back g)) (act (f.inc (f.back g)⁻¹) x.val) = x.val
    rw [← act_mul, ← map_mul, mul_inv_cancel, map_one, act_one]

private theorem δ_prolong {f : Frame K G} (hq : q.comp p.proj.ker.subtype = LinearMap.id)
    {b : Cochain G R p.proj.ker} (hb : n = 0 → b = 0)
    (l : List G) (hl : l.length = n+1) (x : p.proj.ker) :
    δ (prolong p q f b) l x.val = δ b l x := by
  rw [δ_eval, δ_eval]
  have e := del_map (fun t => prolong p q f b t x.val) (fun t => b t x) id l
    (fun t ht => by rw [List.map_id]; exact prolong_on_ker p q hq hb t (by omega) x)
  rw [List.map_id] at e
  exact e

private theorem descend_inv {f : Frame K G} (s : M →ₗ[R] Free G R p.rank)
    (hs : ∀ x, p.proj (s x) = x)
    (w : Cochain G R (Free G R p.rank)) (hw : Invariant f act w n)
    (hker : ∀ l : List G, l.length = n → ∀ x : p.proj.ker, w l x.val = 0) :
    Invariant f ρ (fun l => (w l).comp s) n := by
  intro g l hl x
  have hk : s (ρ (f.inc g) x) - act (f.inc g) (s x) ∈ p.proj.ker := by
    rw [LinearMap.mem_ker, map_sub, hs, p.equiv, hs, sub_self]
  have e := hker (l.map (f.inc g * ·)) (by simp [hl]) ⟨_, hk⟩
  change w (l.map (f.inc g * ·)) (s (ρ (f.inc g) x) - act (f.inc g) (s x)) = 0 at e
  rw [map_sub, hw g l hl, sub_eq_zero] at e
  exact e

/-- If a combination becomes a boundary on the syzygy, subtract an
extended boundary from the corresponding sum of cones. It descends
to M and is a primitive for the original combination. -/
private theorem rich_next {f : Frame K G} (s : M →ₗ[R] Free G R p.rank)
    (hs : ∀ x, p.proj (s x) = x)
    (hq : q.comp p.proj.ker.subtype = LinearMap.id) (h : Rich f ρ (n+1)) :
    Rich (M:=p.proj.ker) f (kerAct p) n := by
  obtain ⟨z, ctrl, hz, hind⟩ := h
  refine ⟨fun i => nextClass p (z i), ctrl.imp_right (escapes_next p),
    fun i => next_closed p (hz i), ?_⟩
  intro t a b hb hb0 e
  let w : Cochain G R (Free G R p.rank) :=
    fun l => (∑ i ∈ t, a i • cone p (z i) l) - δ (prolong p q f b) l
  have hw : Invariant f act w (n+1) := by
    intro g l hl u
    simp only [w, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      δ_inv (prolong_inv p q hb) g l hl u]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [cone_inv p (hz i).1 g l hl u]
  have hk (l : List G) (hl : l.length = n+1) (x : p.proj.ker) : w l x.val = 0 := by
    simp only [w, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      δ_prolong p q hq hb0 l hl x, sub_eq_zero]
    exact e l hl x
  refine hind t a _ (descend_inv p s hs w hw hk) (by simp) ?_
  intro l hl x
  rw [δ_eval]
  change _ = Bar.del (fun u => w u (s x)) l
  rw [← δ_eval]
  unfold w
  rw [δ_sub, δ_sq, sub_zero, δ_linear t a (fun i => cone p (z i)), LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, cone_boundary p l (fun g => (hz i).2 _ (by simp [hl])),
    LinearMap.comp_apply, hs, smul_eq_mul]

private theorem rich_obstruction {f : Frame K G} [Nontrivial R] [Module.Projective R M]
    (h : Rich f ρ n) : ¬ finiteRes G R n M ρ := by
  induction n generalizing M with
  | zero =>
    rw [finiteRes]
    rintro ⟨p⟩
    exact rich_zero h p
  | succ n ih =>
    rw [finiteRes]
    rintro ⟨p, hp⟩
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p.proj LinearMap.id p.onto
    have hs' (x : M) : p.proj (s x) = x := DFunLike.congr_fun hs x
    let q : Free G R p.rank →ₗ[R] p.proj.ker :=
      (LinearMap.id - s.comp p.proj).codRestrict p.proj.ker (fun u => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          map_sub, hs', sub_self])
    have hq : q.comp p.proj.ker.subtype = LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change x.val - s (p.proj x.val) = x.val
      rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero]
    let := Module.Projective.of_split p.proj.ker.subtype q hq
    exact ih (rich_next p q s hs' hq h) hp

/-- An infinite independent family in degree n obstructs FPₙ. -/
theorem not_fp_of_classes {J : Type} [Group J] [Nontrivial R] (h : Bar.IndependentClasses J R n) :
    ¬ TypeFP J R n :=
  rich_obstruction (rich_of_classes h)

/-- A primitive translation character gives an obstruction at its one-norm. -/
theorem kernel_not_fp [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v) :
    ¬ TypeFP (character A v).ker R (weight v) :=
  not_fp_of_classes (Bar.kernel_classes A R v hv)

/-- One group with kernel FP obstructions in every positive degree. -/
theorem all_degrees_not_fp (n : ℕ) :
    Surjective (character DyadicAction.action (slope n)) ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        ¬ TypeFP (character DyadicAction.action (slope n)).ker R (n+1) :=
  ⟨(Bar.all_degrees n).1, fun R _ _ => not_fp_of_classes ((Bar.all_degrees n).2 R)⟩

/-- Nonnegative monoid of a discrete character. -/
def positive {J : Type} [Group J] (χ : J →* Multiplicative ℤ) : Submonoid J where
  carrier := {g | 0 ≤ (χ g).toAdd}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change 0 ≤ (χ (g*h)).toAdd
    rw [map_mul, toAdd_mul]
    exact add_nonneg hg hh

open Bar

private def heightFrame {J : Type} [Group J] (χ : J →* Multiplicative ℤ)
    (onto : Surjective χ) : Frame χ.ker (positive χ) where
  inc := {
    toFun := fun x => ⟨x.val, by
      change 0 ≤ (χ x.val).toAdd
      rw [MonoidHom.mem_ker.mp x.property]
      exact le_refl _⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  back x := ⟨x.val * (onto (χ x.val)).choose⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (onto _).choose_spec, mul_inv_cancel]⟩
  equiv g x := by
    apply Subtype.ext
    change g.val * x.val * (onto (χ (g.val * x.val))).choose⁻¹ =
      g.val * (x.val * (onto (χ x.val)).choose⁻¹)
    rw [mul_assoc, map_mul, MonoidHom.mem_ker.mp g.property, one_mul]

/-- A commuting test cycle in the subgroup for each cochain detects
independence. If supports escape the monoid action, no partial finite
free resolution through the indicated degree exists. -/
private theorem obstruction [Nontrivial R] (f : Frame K G) (hn : n ≠ 0)
    (z : ℕ → List G → R)
    (hi : ∀ i g l, z i (l.map (f.inc g * ·)) = z i l)
    (hc : ∀ i (l : List G), l.length = n+2 → del (z i) l = 0)
    (he : ∀ l : List G, ∀ᶠ i in atTop, ∀ g : G, z i (l.map (g * ·)) = 0)
    (t : ℕ → List K) (ht : ∀ i, (t i).length = n)
    (hcom : ∀ i, (t i).Pairwise Commute)
    (htest : ∀ i k, box (fun l => z i (l.map f.inc)) (t k) = if i = k then 1 else 0) :
    ¬ TypeFP G R n := by
  apply rich_obstruction (f:=f) (ρ:=fun _ : G => (LinearMap.id : R →ₗ[R] R))
  refine ⟨fun i l => LinearMap.toSpanSingleton R R (z i l), Or.inr ?_, ?_, ?_⟩
  · intro l x
    filter_upwards [he l] with i hi' g
    simp only [LinearMap.toSpanSingleton_apply, hi', smul_zero]
  · intro i
    constructor
    · intro g l _ x
      dsimp only
      rw [hi]
      rfl
    · intro l hl
      apply LinearMap.ext
      intro x
      rw [δ_eval]
      change del (fun u => x * z i u) l = 0
      rw [del_mul, hc i l hl, mul_zero]
  intro s a b hb _ e k hk
  let w := fun l : List K => b (l.map f.inc) 1
  have hw : Fixed w n := by
    intro g l hl
    have hh := hb g (l.map f.inc) (by simp [hl]) 1
    simpa only [w, List.map_map, Function.comp_def, map_mul, LinearMap.id_apply] using hh
  have eq : box (fun l => ∑ i ∈ s, a i * z i (l.map f.inc)) (t k) = box (del w) (t k) := by
    apply box_congr
    intro l hl
    have ee := e (l.map f.inc) (by simp [hl, ht]) 1
    rw [δ_eval, del_map _ w f.inc l (fun _ _ => rfl)] at ee
    simpa only [LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using ee
  have bound : box (del w) (t k) = 0 :=
    box_boundary _ (hcom k) w (fun g _ l hl => hw g l (hl.trans (ht k)))
      (fun h => hn (by rw [← ht k, h];rfl))
  rw [box_linear s a (fun i l => z i (l.map f.inc)), bound] at eq
  simpa [htest, hk] using eq

section
open Bar Filter

variable {A B G V R : Type} [CommRing R]

private theorem cup_map (c : B → V →₀ ℤ) (F : List V → R) (f : A → B) (x : A) (xs : List A) :
    cup c F (f x) (xs.map f) = cup (c ∘ f) F x xs := by
  induction xs generalizing F x with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, cup, Function.comp_apply, ih]

/-- Pulling back a cochain amounts to pulling back its vertex coordinates. -/
theorem cochain_map (c : B → V →₀ ℤ) (F : List V → R) (f : A → B) (l : List A) :
    cochain c F (l.map f) = cochain (c ∘ f) F l := by
  cases l with
  | nil => rfl
  | cons x xs => exact cup_map c F f x xs

private theorem lin_escape (f : ℕ → G → V → R)
    (hf : ∀ v, ∀ᶠ i in atTop, ∀ g, f i g v = 0) (a : V →₀ ℤ) :
    ∀ᶠ i in atTop, ∀ g, lin (f i g) a = 0 := by
  induction a using Finsupp.induction with
  | zero => exact Eventually.of_forall (fun _ _ => map_zero _)
  | single_add x k a _ _ ih =>
    filter_upwards [hf x, ih] with i hi hi' g
    simp [lin_single, hi g, hi' g]

private theorem cup_escape_aux (c : G → V →₀ ℤ) (F : ℕ → G → List V → R)
    (hf : ∀ l, ∀ᶠ i in atTop, ∀ g, F i g l = 0) (x : G) (xs : List G) :
    ∀ᶠ i in atTop, ∀ g, cup c (F i g) x xs = 0 := by
  induction xs generalizing x F with
  | nil => exact hf []
  | cons y ys ih =>
    simp only [cup]
    apply lin_escape (fun i g v => cup c (fun l => F i g (v :: l)) y ys)
    intro v
    exact ih (fun i g l => F i g (v :: l)) (fun l => hf (v :: l)) y

variable [Monoid G]

/-- Uniform escape on every vertex tuple passes to cochains because every
successive increment has finite support. -/
theorem cup_escape (c : G → V →₀ ℤ) (e : G → V ≃ V)
    (hc : ∀ g a, c (g * a) = c g + Finsupp.domCongr (e g) (c a))
    (flag : ℕ → List V → R) (hf : ∀ xs : List V, ∀ᶠ i in atTop, ∀ g : G,
      flag i (xs.map (e g)) = 0) (l : List G) :
    ∀ᶠ i in atTop, ∀ g : G, cochain c (flag i) (l.map (g * ·)) = 0 := by
  cases l with
  | nil => exact Eventually.of_forall (fun _ _ => rfl)
  | cons x xs =>
    filter_upwards [cup_escape_aux c (fun i g l => flag i (l.map (e g))) hf x xs]
      with i hi g
    change cup c (flag i) (g * x) (xs.map (g * ·)) = 0
    rw [Bar.cup_transport c g (e g) (hc g)]
    exact hi g

end

/-- A pointwise stabilizer in the kernel makes height well-defined on an
ordered orbit. Levels tending to minus infinity eventually miss the entire
positive orbit of each fixed tuple. -/
private theorem levelFlags (L : GraphAction H V) (χ : H →* Multiplicative ℤ)
    (R : Type) [CommRing R] (a : Cliques L n)
    (hfix : ∀ g : H, (∀ i, L.act g (a.val i) = a.val i) → χ g = 1) :
    ∃ F : ℕ → List V → R,
      (∀ i l, F i l ≠ 0 → ∃ g, (List.ofFn a.val).map (L.act g) = l) ∧
      (∀ i g, F i ((List.ofFn a.val).map (L.act g)) =
        if (χ g).toAdd = -(i : ℤ) then 1 else 0) ∧
      (∀ g, χ g = 1 → ∀ i l, F i (l.map (L.act g)) = F i l) ∧
      ∀ l : List V, ∀ᶠ i in atTop, ∀ g, 0 ≤ (χ g).toAdd → F i (l.map (L.act g)) = 0 := by
  classical
  let move (g : H) := (List.ofFn a.val).map (L.act g)
  let P (i : ℕ) (xs : List V) := ∃ g, (χ g).toAdd = -(i : ℤ) ∧ move g = xs
  have mul (g h : H) : move (g*h) = (move h).map (L.act g) := by
    unfold move
    rw [List.map_map]
    exact congrArg (fun f => (List.ofFn a.val).map f) (funext (L.mul g h))
  have pull (g h : H) (xs : List V) (e : move g = xs.map (L.act h)) :
      move (h⁻¹*g) = xs := by
    rw [mul, e, List.map_map, show L.act h⁻¹ ∘ L.act h = id from funext (fun v => by
      change L.act h⁻¹ (L.act h v) = v
      rw [← L.mul, inv_mul_cancel, L.one]), List.map_id]
  have unique (g h : H) (e : move g = move h) : χ g = χ h := by
    have he := pull g h (List.ofFn a.val) e
    unfold move at he
    rw [List.map_ofFn, List.ofFn_inj] at he
    have hf := hfix (h⁻¹*g) (fun i => congrFun he i)
    rw [map_mul, map_inv, inv_mul_eq_one] at hf
    exact hf.symm
  refine ⟨fun i l => if P i l then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro i xs h
    have hP : P i xs := by
      by_contra hnP
      exact h (ite_eq_right hnP)
    obtain ⟨g,_,he⟩ := hP
    exact ⟨g,he⟩
  · intro i h
    have iff : P i (move h) ↔ (χ h).toAdd = -(i : ℤ) := by
      constructor
      · rintro ⟨g,hg,he⟩
        rwa [← unique g h he]
      · exact fun e => ⟨h,e,rfl⟩
    exact if_congr iff rfl rfl
  · intro h hh i xs
    have iff : P i (xs.map (L.act h)) ↔ P i xs := by
      constructor
      · rintro ⟨g,hg,he⟩
        exact ⟨h⁻¹*g, by rw [map_mul, map_inv, hh, inv_one, one_mul, hg], pull g h xs he⟩
      · rintro ⟨g,hg,he⟩
        exact ⟨h*g, by rw [map_mul, hh, one_mul, hg], by rw [mul, he]⟩
    exact if_congr iff rfl rfl
  · intro xs
    by_cases hx : ∃ h, move h = xs
    · obtain ⟨h,rfl⟩ := hx
      filter_upwards [eventually_gt_atTop (-(χ h).toAdd).toNat] with i hi g hg
      apply ite_eq_right
      rintro ⟨u,hu,he⟩
      rw [← mul] at he
      rw [unique u (g*h) he, map_mul, toAdd_mul] at hu
      omega
    · refine Eventually.of_forall (fun i g _ => ite_eq_right ?_)
      rintro ⟨u,_,he⟩
      exact hx ⟨g⁻¹*u,pull u g xs he⟩

/-- A sorted clique whose pointwise stabilizer is killed by a discrete character
obstructs type FP of the positive monoid in the clique degree. -/
theorem graph_not_fp (L : GraphAction H V) (χ : H →* Multiplicative ℤ)
    (onto : Surjective χ) (R : Type) [CommRing R] [Nontrivial R] (hn : n ≠ 0)
    (r : V → V → Prop) (ha : ∀ x y, r x y → ¬ r y x)
    (hr : ∀ g : H, ∀ x y, r x y → r (L.act g x) (L.act g y))
    (a : Cliques L n) (hs : ∀ i j, i < j → r (a.val i) (a.val j))
    (hfix : ∀ g : H, (∀ i, L.act g (a.val i) = a.val i) → χ g = 1) :
    ¬ TypeFP (positive (χ.comp (SemidirectProduct.rightHom : ProductGroup L →* H))) R n := by
  let φ := χ.comp (SemidirectProduct.rightHom : ProductGroup L →* H)
  have surj : Surjective φ := by
    intro z
    obtain ⟨g,hg⟩ := onto z
    exact ⟨⟨1,g⟩,hg⟩
  let f : Frame (preimageGroup L χ.ker) (positive φ) := heightFrame φ surj
  let c (x : positive φ) := (expon L x.val.left).toAdd
  let e (x : positive φ) := reindex L x.val.right
  have hc (g x : positive φ) : c (g*x) = c g + Finsupp.domCongr (e g) (c x) := by
    change (expon L (g.val.left * artinAction L g.val.right x.val.left)).toAdd = _
    rw [map_mul,toAdd_mul,expon_act]
    rfl
  obtain ⟨F,hF,heval,hinv,hesc⟩ := levelFlags L χ R a hfix
  let g (i : ℕ) := (onto (Multiplicative.ofAdd (-(i : ℤ)))).choose
  have hg (i : ℕ) : (χ (g i)).toAdd = -(i : ℤ) :=
    congrArg Multiplicative.toAdd (onto (Multiplicative.ofAdd (-(i : ℤ)))).choose_spec
  let vs (i : ℕ) := (List.ofFn a.val).map (L.act (g i))
  have sorted (h : H) : ((List.ofFn a.val).map (L.act h)).Pairwise r :=
    (List.pairwise_ofFn.mpr (fun i j => hs i j)).map (L.act h) (hr h)
  have supp (i : ℕ) (l : List V) (hl : F i l ≠ 0) : l.Pairwise r := by
    obtain ⟨h,rfl⟩ := hF i l hl
    exact sorted h
  refine obstruction f hn (fun i => cochain c (F i)) ?_ (fun i => cocycle c (F i)) ?_
    (fun i => (vs i).map (vertex L χ.ker)) (by simp [vs]) ?_ ?_
  · intro i u l
    have hu : χ u.val.right = 1 := u.property
    have hi : (fun xs => F i (xs.map (e (f.inc u)))) = F i :=
      funext (hinv u.val.right hu i)
    cases l with
    | nil => rfl
    | cons x xs =>
      change cup c (F i) (f.inc u*x) (xs.map (f.inc u * ·)) = cup c (F i) x xs
      rw [cup_transport c _ _ (hc (f.inc u)), hi]
  · apply cup_escape c e hc F
    intro xs
    filter_upwards [hesc xs] with i hi x
    exact hi x.val.right x.property
  · intro i
    unfold vs
    rw [List.pairwise_map,List.pairwise_map]
    apply List.pairwise_ofFn.mpr
    intro k j hkj
    exact commute_vertex L χ.ker _ _ (L.preserve (g i) _ _ (a.property k j hkj.ne))
  · intro i k
    have hpull : (fun l => cochain c (F i) (l.map f.inc)) =
        cochain (cross L χ.ker) (F i) := funext (cochain_map c (F i) f.inc)
    rw [hpull, box_cup _ _ (cross_vertex L χ.ker), alternating_sorted ha _ (supp i) _ (sorted (g k))]
    rw [heval, hg]
    exact if_congr (by omega) rfl rfl

/-- The sum of the label equations around a closed clique annihilates the
translation of every element fixing all its vertices. -/
private theorem closed_stabilizer (A : OrderAction U X) (p : Pattern X d n)
    (hc : ClosedEdges p.x p.y univ) (g : Actors A d)
    (hf : ∀ i, (arrows A d).act g ((listClique A (p,0)).val i) =
      (listClique A (p,0)).val i) :
    pair (signature p.c univ) (Z g) = 0 := by
  apply (stabilizer_projection p (Z g)).mp _ univ hc
  refine ⟨B g,fun i => ?_⟩
  have hx : A.go g.1.right (p.x i) = p.x i := congrArg Arrow.x (hf i)
  have hy : A.go g.1.right (p.y i) = p.y i := congrArg Arrow.y (hf i)
  have hk : 0 + (B g (A.go g.1.right (p.x i)) - B g (A.go g.1.right (p.y i))) +
      pair (step (p.c i)) (Z g) = 0 := congrArg Arrow.k (hf i)
  rwa [hx,hy,zero_add] at hk

/-- A primitive ray fails the homological finiteness test for its own
nonnegative monoid in the first degree given by its integral norm. -/
theorem positive_not_fp [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v) :
    ¬ TypeFP (positive (character A v)) R (weight v) := by
  have onto : Surjective (coord A v) := by
    intro z
    obtain ⟨g,hg⟩ := character_onto A hv z
    exact ⟨g.right,hg⟩
  have hne : v ≠ 0 := by
    rintro rfl
    obtain ⟨z,hz⟩ := hv
    simp [pair] at hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  change v j ≠ 0 at hj
  have hw : 0 < weight v :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,Int.natAbs_pos.mpr hj⟩
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [he]
  have aux (w : Vec d) (hj' : 0 < w j) (hw' : weight w = n+1)
      (hz : ∀ z, pair w z = 0 → pair v z = 0) :
      ¬ TypeFP (positive (character A v)) R (n+1) := by
    obtain ⟨p,hp,hp',hs⟩ := Bar.cycleSorted X w j hj' hw'
    apply graph_not_fp (arrows A d) (coord A v) onto R (Nat.succ_ne_zero n)
      (fun x y => x.x < y.x) (fun _ _ h => h.not_gt)
      (fun g _ _ h => (A.go g.1.right).strictMono h)
      (listClique A (p,0)) (fun _ _ h => hs h)
    intro g hg
    have h0 := closed_stabilizer A p hp g hg
    rw [hp'] at h0
    exact congrArg Multiplicative.ofAdd (hz _ h0)
  rcases lt_or_gt_of_ne hj with hn|hn
  · refine aux (-v) (by simpa) (by simpa [weight] using he) ?_
    intro z hz
    simpa [pair, Finset.sum_neg_distrib] using hz
  · exact aux v hn he (fun _ h => h)

private theorem finiteRes_step {n : ℕ} {ρ : G → M →ₗ[R] M}
    (h : finiteRes G R (n+1) M ρ) : finiteRes G R n M ρ := by
  induction n generalizing M with
  | zero =>
    obtain ⟨p,_⟩ := h
    exact ⟨p⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := h
    exact ⟨p,ih hp⟩

theorem typeFP_of_le {m n : ℕ} (h : m ≤ n) (hf : TypeFP G R n) : TypeFP G R m := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih (finiteRes_step hf)

/-- The same exclusion holds in every higher degree. -/
theorem positive_not_fp_of_le [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v)
    {m : ℕ} (hm : weight v ≤ m) :
    ¬ TypeFP (positive (character A v)) R m :=
  fun h => positive_not_fp A R v hv (typeFP_of_le hm h)

/-- The nonnegative submonoid of a real character. -/
def nonnegative {J : Type} [Group J] (χ : J → ℝ) (hc : RealCharacter J χ) :
    Submonoid J where
  carrier := {g | 0 ≤ χ g}
  one_mem' := by
    have h := hc.1 1 1
    rw [one_mul] at h
    change 0 ≤ χ 1
    linarith
  mul_mem' {g h} hg hh := by
    change 0 ≤ χ (g*h)
    rw [hc.1]
    exact add_nonneg hg hh

/-- Homological Sigma via the finite-resolution condition on the
nonnegative monoid of the given nonzero character. -/
def HomSigma (J R : Type) [Group J] [CommRing R] (χ : J → ℝ) (n : ℕ) : Prop :=
  ∃ hc : RealCharacter J χ, TypeFP (nonnegative χ hc) R n

/-- All excluded real rays fail homological Sigma, independently of the
geometric inputs. -/
theorem hom_sigma_necessary [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (w : Fin d → ℝ) (m : ℕ)
    (hs : HomSigma (Ambient A d) R (realLift A w) m) :
    ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by
  obtain ⟨hc,hfp⟩ := hs
  rintro v hv hm ⟨t,ht,he⟩
  have e : nonnegative (realLift A w) hc = positive (character A v) := by
    ext g
    change 0 ≤ realLift A w g ↔ 0 ≤ (character A v g).toAdd
    rw [real_lift_integral A w he, mul_nonneg_iff_of_pos_left ht]
    exact_mod_cast (Iff.rfl : 0 ≤ (character A v g).toAdd ↔ _)
  rw [e] at hfp
  exact positive_not_fp_of_le A R v hv hm hfp

/-- In particular the necessary condition is the same one as for
ordered clique stabilizers. -/
theorem hom_sigma_stabilizers [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (hd : 0 < d)
    (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ)
    (hs : HomSigma (Ambient A d) R (realLift A w) m) : Nonvanishing A w m :=
  (stabilizer_rays A hd w hw m).mpr (hom_sigma_necessary A R w m hs)

/-- On the explicit line every integer is ruled out immediately above
its designated degree, over all nonzero commutative rings. -/
theorem dyadic_omission (m : ℕ) (R : Type) [CommRing R] [Nontrivial R] :
    ¬ HomSigma (Ambient DyadicAction.action 2) R (sigmaPath DyadicAction.action m) (m+1) := by
  let : Infinite DyadicAction.Points := DyadicAction.infinite_points
  intro h
  have hv : Primitive (slope m) := ⟨step (1,false),by simp [pair,step,slope]⟩
  apply hom_sigma_necessary DyadicAction.action R _ _ h (slope m) hv
    (by simp [weight,Fin.sum_univ_two,slope])
  refine ⟨1,one_pos,?_⟩
  intro i
  by_cases hi : i = 0 <;> simp [slope,hi]

/-- Transport the independent classes across an isomorphism, retaining
the concrete cocycle and coboundary conditions. -/
theorem transport_classes {J L : Type} [Group J] [Group L] (e : J ≃* L)
    (h : IndependentClasses L R n) : IndependentClasses J R n := by
  obtain ⟨z,hz,hind⟩ := h
  refine ⟨fun i l => z i (l.map e),fun i => ⟨?_,?_⟩,?_⟩
  · intro g l hl
    simpa only [List.map_map, Function.comp_def, map_mul] using
      (hz i).1 (e g) (l.map e) (by simp [hl])
  · intro l hl
    rw [← del_map (z i) _ e l (fun _ _ => rfl)]
    exact (hz i).2 _ (by simp [hl])
  · intro s a b hb he
    refine hind s a (fun l => b (l.map e.symm)) ?_ ?_
    · intro g l hl
      simpa only [List.map_map, Function.comp_def, map_mul] using
        hb (e.symm g) (l.map e.symm) (by simp [hl])
    · intro l hl
      rw [← del_map b _ e.symm l (fun _ _ => rfl)]
      simpa [Function.comp_def] using he (l.map e.symm) (by simp [hl])

/-- The homological obstruction persists in the proper finite-index subgroups. -/
theorem proper_obstructions :
    ∃ K : ℕ → Subgroup (Ambient DyadicAction.action 2), Injective K ∧
      ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
        Surjective f ∧ ∀ (R : Type) [CommRing R] [Nontrivial R],
          IndependentClasses f.ker R (n+1) ∧ ¬ TypeFP f.ker R (n+1) := by
  have aux (n : ℕ) : ∃ K : Subgroup (Ambient DyadicAction.action 2), K.index = n+2 ∧
      K ≠ ⊤ ∧ ∃ f : K →* Multiplicative ℤ, Surjective f ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        IndependentClasses f.ker R (n+1) ∧ ¬ TypeFP f.ker R (n+1) := by
    obtain ⟨K,hi,hK,f,hf,⟨e⟩⟩ := finite_cover _ (Bar.all_degrees n).1 n
    refine ⟨K,hi,hK,f,hf,fun R _ _ => ?_⟩
    have h := transport_classes e ((Bar.all_degrees n).2 R)
    exact ⟨h,not_fp_of_classes h⟩
  choose K hK using aux
  refine ⟨K,?_,hK⟩
  intro i j he
  have hi := (hK i).1
  rw [he,(hK j).1] at hi
  omega

end Resolution

section ArtinTorsion

open SemidirectProduct

/-- Conjugation permutes the free letters indexed by all group elements. -/
private def freeConj (J : Type) [Group J] : J →* MulAut (FreeGroup J) where
  toFun g := FreeGroup.freeGroupCongr (MulAut.conj g).toEquiv
  map_one' := by
    apply MulEquiv.ext
    intro w
    change FreeGroup.map (MulAut.conj (1 : J)) w = w
    rw [map_one]
    exact FreeGroup.map.id w
  map_mul' g h := by
    apply MulEquiv.ext
    intro w
    change FreeGroup.map (MulAut.conj (g*h)) w =
      FreeGroup.map (MulAut.conj g) (FreeGroup.map (MulAut.conj h) w)
    rw [map_mul, FreeGroup.map.comp]
    rfl

private theorem freeConj_of {J : Type} [Group J] (g h : J) :
    freeConj J g (FreeGroup.of h) = FreeGroup.of (g * h * g⁻¹) :=
  FreeGroup.map.of

/-- Evaluation of the free word followed by the acting element. -/
private def foldConj (J : Type) [Group J] : FreeGroup J ⋊[freeConj J] J →* J :=
  SemidirectProduct.lift FreeGroup.prod (MonoidHom.id _) (by
    intro g
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, freeConj_of,
      FreeGroup.prod.of, MonoidHom.id_apply, MulAut.conj_apply])

variable (L : GraphAction H V)

private theorem letter_comm {x y : V} (h : L.edge x y) :
    Commute (letter L x) (letter L y) :=
  mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (commute_letter L h))

private theorem free_comm {x y : V} (h : L.edge x y) :
    Commute (inl (FreeGroup.of (letter L x)) :
      FreeGroup (RAAG L) ⋊[freeConj (RAAG L)] RAAG L) (inr (letter L y)) := by
  apply SemidirectProduct.ext
  · simp only [mul_left, left_inl, right_inl, left_inr, right_inr, map_one,
      mul_one, one_mul, freeConj_of, (letter_comm L (L.sym x y h)).eq,
      mul_inv_cancel_right]
  · simp

/-- Move a single generator into a free factor indexed by elements of the
original group. The other generators continue to act by conjugation. -/
private theorem splitLetter (x : V) :
    ∃ j : RAAG L →* FreeGroup (RAAG L) ⋊[freeConj (RAAG L)] RAAG L,
      (foldConj (RAAG L)).comp j = MonoidHom.id _ ∧
      (j (letter L x)).right = 1 ∧
      ∀ y, y ≠ x → (j (letter L y)).right = letter L y := by
  classical
  let f (y : V) : FreeGroup (RAAG L) ⋊[freeConj (RAAG L)] RAAG L :=
    if y = x then inl (FreeGroup.of (letter L y)) else inr (letter L y)
  have hf (a b : V) (h : L.edge a b) : Commute (f a) (f b) := by
    by_cases ha : a = x
    · subst a
      have hb : b ≠ x := by rintro rfl; exact L.irr _ h
      simpa only [f, ite_true, hb, ite_false] using free_comm L h
    · by_cases hb : b = x
      · subst b
        simpa only [f, ha, ite_false, ite_true] using (free_comm L (L.sym _ _ h)).symm
      · simpa only [f, ha, hb, ite_false] using (letter_comm L h).map
          (inr : RAAG L →* FreeGroup (RAAG L) ⋊[freeConj (RAAG L)] RAAG L)
  let j : RAAG L →* FreeGroup (RAAG L) ⋊[freeConj (RAAG L)] RAAG L :=
    PresentedGroup.toGroup (f:=f) (by
      rintro r ⟨a,b,h,rfl⟩
      simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
      rw [(hf a b h).eq, mul_inv_cancel_right, mul_inv_cancel])
  have hj (a : V) : j (letter L a) = f a := PresentedGroup.toGroup.of _
  refine ⟨j, ?_, by simp [hj, f], fun y hy => by simp [hj, f, hy]⟩
  apply PresentedGroup.ext
  intro a
  change foldConj (RAAG L) (j (letter L a)) = letter L a
  rw [hj]
  by_cases ha : a = x <;> simp [f,ha,foldConj]

/-- Finite dependence on generators, expressed via comparison of endomorphisms. -/
private theorem support_exists (g : RAAG L) :
    ∃ s : Finset V, ∀ p q : RAAG L →* RAAG L,
      (∀ x ∈ s, p (letter L x) = q (letter L x)) → p g = q g := by
  classical
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective (relations L) g
  induction w with
  | one => exact ⟨∅, fun _ _ _ => by simp⟩
  | of x => exact ⟨{x}, fun _ _ h => h x (by simp)⟩
  | inv_of x ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s,fun p q h => ?_⟩
    rw [map_inv,map_inv,map_inv,hs p q h]
  | mul x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun p q h => ?_⟩
    rw [map_mul,map_mul,map_mul,hs p q (fun i hi => h i (mem_union_left _ hi)),
      ht p q (fun i hi => h i (mem_union_right _ hi))]

/-- Every right-angled Artin group is torsion-free, with no finiteness
assumption on its graph. Removing one generator reduces the support and
has kernel embedded in a free group via the conjugation construction. -/
theorem raag_torsion_free (g : RAAG L) (m : ℕ) (hm : 0 < m) (h : g^m = 1) : g = 1 := by
  classical
  obtain ⟨s,hs⟩ := support_exists L g
  induction s using Finset.induction_on generalizing g with
  | empty => exact hs (MonoidHom.id _) 1 (by simp)
  | @insert x s _ ih =>
    obtain ⟨j,hj,hx,hy⟩ := splitLetter L x
    let r := rightHom.comp j
    have hr : r g = 1 := by
      apply ih (r g) (by rw [← map_pow, h, map_one])
      intro p q hp
      apply hs (p.comp r) (q.comp r)
      intro z hz
      change p (j (letter L z)).right = q (j (letter L z)).right
      by_cases he : z = x
      · rw [he,hx,map_one,map_one]
      · rw [hy z he, hp z ((mem_insert.mp hz).resolve_left he)]
    have he : j g = inl (j g).left := SemidirectProduct.ext rfl hr
    have hw : (j g).left ^ m = 1 := by
      apply (inl_injective (φ:=freeConj (RAAG L)))
      rw [map_pow, ← he, map_one, ← map_pow, h, map_one]
    have hb : (j g).left = 1 := pow_left_injective hm.ne' (hw.trans (one_pow m).symm)
    have hback : foldConj (RAAG L) (j g) = g := DFunLike.congr_fun hj g
    rw [← hback, he, hb, map_one, map_one]

end ArtinTorsion

/-- A periodic element in a semidirect product projects to a periodic element.
When the projection is trivial it belongs to the left factor. -/
private theorem semidirect_torsion_free {N G : Type} [Group N] [Group G]
    {φ : G →* MulAut N} (g : N ⋊[φ] G) (k : ℕ)
    (hN : ∀ a : N, a ^ k = 1 → a = 1)
    (hG : ∀ b : G, b ^ k = 1 → b = 1) (h : g ^ k = 1) : g = 1 := by
  have hr : g.right = 1 := by
    apply hG
    change (SemidirectProduct.rightHom g) ^ k = 1
    rw [← map_pow, h, map_one]
  have hi : SemidirectProduct.inl g.left = g := SemidirectProduct.ext rfl hr.symm
  refine SemidirectProduct.ext (hN g.left ?_) hr
  apply SemidirectProduct.inl_injective (φ := φ)
  rw [map_pow, hi, h, map_one]

/-- An order-preserving bijection with a nonfixed point has an infinite
orbit, increasing or decreasing according to the first step. -/
theorem DyadicAction.F_torsion_free (g : DyadicAction.F) (k : ℕ) (hk : 0 < k)
    (h : g ^ k = 1) : g = 1 := by
  apply Subtype.ext
  apply OrderIso.ext
  funext x
  change g.val x = x
  rcases lt_trichotomy (g.val x) x with hx | hx | hx
  · have hanti : StrictAnti (fun i : ℕ => (g ^ i).val x) := by
      apply strictAnti_nat_of_succ_lt
      intro i
      rw [pow_succ]
      exact (g ^ i).val.strictMono hx
    have he := hanti hk
    simp only [pow_zero, h] at he
    exact (lt_irrefl _ he).elim
  · exact hx
  · have hmono : StrictMono (fun i : ℕ => (g ^ i).val x) := by
      apply strictMono_nat_of_lt_succ
      intro i
      rw [pow_succ]
      exact (g ^ i).val.strictMono hx
    have he := hmono hk
    simp only [pow_zero, h] at he
    exact (lt_irrefl _ he).elim

theorem actors_torsion_free (A : OrderAction U X) (d : ℕ) (g : Actors A d) (k : ℕ)
    (hk : 0 < k) (hU : ∀ b : U, b ^ k = 1 → b = 1) (h : g ^ k = 1) : g = 1 := by
  apply Prod.ext
  · refine semidirect_torsion_free g.1 k (fun _ => (pow_eq_one_iff_left hk.ne').mp) hU ?_
    change (MonoidHom.fst _ _ g) ^ k = 1
    rw [← map_pow, h, map_one]
  · apply (pow_eq_one_iff_left hk.ne').mp
    change (MonoidHom.snd _ _ g) ^ k = 1
    rw [← map_pow, h, map_one]

theorem ambient_torsion_free (A : OrderAction U X) (d : ℕ) (g : Ambient A d) (k : ℕ)
    (hk : 0 < k) (hU : ∀ b : U, b ^ k = 1 → b = 1) (h : g ^ k = 1) : g = 1 :=
  semidirect_torsion_free g k (fun a => raag_torsion_free (arrows A d) a k hk)
    (fun b => actors_torsion_free A d b k hk hU) h

/-- For the dyadic action the ambient group is torsion-free in every dimension. -/
theorem dyadic_torsion_free (d : ℕ) (g : Ambient DyadicAction.action d) (m : ℕ)
    (hm : 0 < m) (h : g ^ m = 1) : g = 1 :=
  ambient_torsion_free DyadicAction.action d g m hm
    (fun b => DyadicAction.F_torsion_free b m hm) h

namespace DyadicAction

/-- An aligned dyadic interval, represented by its rational endpoints. -/
def Aligned (a b : ℚ) : Prop :=
  ∃ (k m : ℕ), a = (k : ℚ) / 2^m ∧ b = ((k : ℚ)+1) / 2^m

def Span (g : F) (a b c d : ℚ) : Prop :=
  ∀ (x : D) (t : ℚ), 0 ≤ t → t ≤ 1 → (x : ℚ) = a + (b-a)*t →
    (g.val x : ℚ) = c + (d-c)*t

def Rot (f : F) : Prop :=
  Span f 0 (1/4) 0 (1/2) ∧ Span f (1/4) (1/2) (1/2) (3/4) ∧ Span f (1/2) 1 (3/4) 1

def rotQ (x : ℚ) := if x ≤ 1/4 then 2*x else if x ≤ 1/2 then x+1/4 else (x+1)/2

/-- The basic tree rotation. It replaces the three leaves 00, 01, 1 by
0, 10, 11, preserving the coordinate inside each corresponding interval. -/
theorem rotation : ∃ f : F, Rot f := by
  let q := powTwo (-2)
  let h := powTwo (-1)
  have eq : (q : ℚ) = 1/4 := by
    change (2:ℚ)^(-2:ℤ) = 1/4
    norm_num
  have eh : (h : ℚ) = 1/2 := by
    change (2:ℚ)^(-1:ℤ) = 1/2
    norm_num
  have hq0 : (0:D) ≤ q := show (0:ℚ) ≤ (q:ℚ) by linarith
  have hqh : q ≤ h := show (q:ℚ) ≤ (h:ℚ) by linarith
  have hh1 : h ≤ (1:D) := show (h:ℚ) ≤ 1 by linarith
  obtain ⟨a,ha,ea⟩ := affine 0 0 1
  obtain ⟨b,hb,eb⟩ := affine 0 q 0
  obtain ⟨c,hc,ec⟩ := affine 1 1 (-1)
  have fa (x : D) : (a x : ℚ) = 2 * (x:ℚ) := by
    rw [ea]
    change (0:ℚ) + 2^(1:ℤ) * ((x:ℚ) - 0) = _
    norm_num
  have fb (x : D) : (b x : ℚ) = (x:ℚ) + 1/4 := by
    rw [eb]
    change (q:ℚ) + 2^(0:ℤ) * ((x:ℚ) - 0) = _
    rw [eq,zpow_zero]
    ring
  have fc (x : D) : (c x : ℚ) = ((x:ℚ) + 1)/2 := by
    rw [ec]
    change (1:ℚ) + 2^(-1:ℤ) * ((x:ℚ) - 1) = _
    rw [zpow_neg,zpow_one]
    ring
  obtain ⟨u,hu,ul,ur⟩ := stitch pl_one ha 0 (by
    change (0:D) = a 0
    apply Subtype.ext
    rw [fa]
    change (0:ℚ) = 2 * 0
    norm_num)
  obtain ⟨v,hv,vl,vr⟩ := stitch hu hb q (by
    rw [ur _ hq0]
    apply Subtype.ext
    rw [fa,fb]
    linarith)
  obtain ⟨w,hw,wl,wr⟩ := stitch hv hc h (by
    rw [vr _ hqh]
    apply Subtype.ext
    rw [fb,fc]
    linarith)
  obtain ⟨f,hf,fl,fr⟩ := stitch hw pl_one 1 (by
    rw [wr _ hh1]
    change c 1 = 1
    apply Subtype.ext
    rw [fc]
    change ((1:ℚ)+1)/2 = 1
    norm_num)
  have supp : Supported f 0 1 := by
    intro x hx
    rcases hx with hx|hx
    · have xq := hx.trans hq0
      have xh := xq.trans hqh
      rw [fl x (xh.trans hh1), wl x xh, vl x xq]
      exact ul _ hx
    · exact fr _ hx
  refine ⟨⟨f,hf,supp⟩,?_,?_,?_⟩
  · intro x t ht ht' hx
    have h0 : (0:D) ≤ x := show (0:ℚ) ≤ (x:ℚ) by linarith
    have hq : x ≤ q := show (x:ℚ) ≤ (q:ℚ) by linarith
    have hh := hq.trans hqh
    change (f x : ℚ) = _
    rw [fl x (hh.trans hh1),wl x hh,vl x hq,ur x h0,fa]
    linarith
  · intro x t ht ht' hx
    have hq : q ≤ x := show (q:ℚ) ≤ (x:ℚ) by linarith
    have hh : x ≤ h := show (x:ℚ) ≤ (h:ℚ) by linarith
    change (f x : ℚ) = _
    rw [fl x (hh.trans hh1),wl x hh,vr x hq,fb]
    linarith
  · intro x t ht ht' hx
    have hh : h ≤ x := show (h:ℚ) ≤ (x:ℚ) by linarith
    have h1 : x ≤ (1:D) := show (x:ℚ) ≤ 1 by linarith
    change (f x : ℚ) = _
    rw [fl x h1,wr x hh,fc]
    linarith

def rightAffine : D ≃o D where
  toFun x := (1 + x) * powTwo (-1)
  invFun x := x + x - 1
  left_inv x := by
    apply Subtype.ext
    change (1 + (x:ℚ)) * (2:ℚ)^(-1:ℤ) + (1 + (x:ℚ)) * (2:ℚ)^(-1:ℤ) - 1 = (x:ℚ)
    norm_num
    ring
  right_inv x := by
    apply Subtype.ext
    change (1 + ((x:ℚ) + (x:ℚ) - 1)) * (2:ℚ)^(-1:ℤ) = (x:ℚ)
    norm_num
    ring
  map_rel_iff' := by
    intro x y
    change (1 + (x:ℚ)) * (2:ℚ)^(-1:ℤ) ≤ (1 + (y:ℚ)) * (2:ℚ)^(-1:ℤ) ↔ (x:ℚ) ≤ (y:ℚ)
    norm_num

theorem rightAffine_apply (x : D) :
    (rightAffine x : ℚ) = (1 + (x:ℚ)) / 2 := by
  change (1 + (x:ℚ)) * (2:ℚ)^(-1:ℤ) = _
  rw [zpow_neg_one]
  exact (div_eq_mul_inv _ _).symm

theorem rightAffine_symm (x : D) :
    (rightAffine.symm x : ℚ) = 2 * (x:ℚ) - 1 := by
  change (x:ℚ) + (x:ℚ) - 1 = _
  rw [two_mul]

theorem pl_rightAffine : PL rightAffine := by
  refine ⟨∅,fun x y _ _ => ⟨-1,fun z _ _ => ?_⟩⟩
  rw [rightAffine_apply,rightAffine_apply,zpow_neg_one]
  ring

theorem right_support (g : F) (x : D) (hx : (x:ℚ) ≤ 1/2 ∨ 1 ≤ (x:ℚ)) :
    rightAffine (g.val (rightAffine.symm x)) = x := by
  have h : rightAffine.symm x ≤ 0 ∨ 1 ≤ rightAffine.symm x := by
    change (rightAffine.symm x : ℚ) ≤ 0 ∨ 1 ≤ (rightAffine.symm x : ℚ)
    rw [rightAffine_symm]
    rcases hx with h|h
    · left; linarith
    · right; linarith
  rw [g.property.2 _ h, rightAffine.apply_symm_apply]

/-- Rescale an element to the right half of the interval. -/
def liftRight : F →* F where
  toFun g := ⟨rightAffine * g.val * rightAffine⁻¹,
    pl_mul (pl_mul pl_rightAffine g.property.1) (pl_inv pl_rightAffine), by
      intro x hx
      apply right_support
      rcases hx with h|h
      · left
        have : (x:ℚ) ≤ 0 := h
        linarith
      · exact Or.inr h⟩
  map_one' := Subtype.ext (show rightAffine * 1 * rightAffine⁻¹ = 1 from by simp)
  map_mul' g h := by
    apply Subtype.ext
    change rightAffine * (g.val * h.val) * rightAffine⁻¹ =
      (rightAffine * g.val * rightAffine⁻¹) * (rightAffine * h.val * rightAffine⁻¹)
    simp only [mul_assoc,inv_mul_cancel_left]

theorem lift_left (g : F) (x : D) (hx : (x:ℚ) ≤ 1/2) :
    (liftRight g).val x = x := right_support g x (Or.inl hx)

theorem lift_span {g : F} {a b c d : ℚ} (hs : Span g a b c d) :
    Span (liftRight g) ((1+a)/2) ((1+b)/2) ((1+c)/2) ((1+d)/2) := by
  intro x t ht ht' hx
  change (rightAffine (g.val (rightAffine.symm x)) : ℚ) = _
  rw [rightAffine_apply,hs _ t ht ht' (by rw [rightAffine_symm,hx]; ring)]
  ring

def RotSub (f : F) : Subgroup F := Subgroup.closure ({f, liftRight f} : Set F)

private theorem rot_tail {f : F} (hf : Rot f) (x : D)
    (hx : rightAffine 0 ≤ x) (hx' : x ≤ 1) : f.val x = rightAffine x := by
  have hl : (rightAffine 0 : ℚ) ≤ (x:ℚ) := hx
  rw [rightAffine_apply] at hl
  change (1+(0:ℚ))/2 ≤ (x:ℚ) at hl
  have hu : (x:ℚ) ≤ 1 := hx'
  apply Subtype.ext
  rw [rightAffine_apply,hf.2.2 x (2*(x:ℚ)-1) (by linarith) (by linarith) (by ring)]
  ring

/-- On the right half the rotation is exactly the affine rescaling. Hence
conjugating a rescaled map by it carries out a second rescaling. -/
theorem lift_twice {f : F} (hf : Rot f) (g : F) :
    liftRight (liftRight g) = f * liftRight g * f⁻¹ := by
  have hb : rightAffine 0 ≤ (1:D) := by
    change (rightAffine 0 : ℚ) ≤ 1
    rw [rightAffine_apply]
    change (1+(0:ℚ))/2 ≤ 1
    norm_num
  have hl (x : D) (hx : x ≤ rightAffine 0) : (liftRight g).val x = x := by
    apply lift_left
    have hh : (x:ℚ) ≤ (rightAffine 0 : ℚ) := hx
    rw [rightAffine_apply] at hh
    change (x:ℚ) ≤ (1+(0:ℚ))/2 at hh
    simpa using hh
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Subtype.ext
  apply OrderIso.ext
  funext x
  change rightAffine ((liftRight g).val (rightAffine.symm (f.val x))) =
    f.val ((liftRight g).val x)
  rcases le_total x (rightAffine 0) with h|h
  · have hh : rightAffine.symm (f.val x) ≤ rightAffine 0 := by
      apply rightAffine.le_iff_le.mp
      rw [rightAffine.apply_symm_apply, ← rot_tail hf _ le_rfl hb]
      exact f.val.monotone h
    rw [hl _ hh, rightAffine.apply_symm_apply, hl x h]
  rcases le_total x 1 with ht|ht
  · have hm : rightAffine 0 ≤ (liftRight g).val x := by
      exact (hl _ le_rfl).symm.le.trans ((liftRight g).val.monotone h)
    have hm' : (liftRight g).val x ≤ 1 :=
      ((liftRight g).val.monotone ht).trans (fixes_one _).le
    rw [rot_tail hf x h ht, rightAffine.symm_apply_apply,rot_tail hf _ hm hm']
  · change (liftRight (liftRight g)).val (f.val x) = _
    rw [f.property.2 x (Or.inr ht), (liftRight g).property.2 x (Or.inr ht),
      f.property.2 x (Or.inr ht), (liftRight (liftRight g)).property.2 x (Or.inr ht)]

/-- The subgroup generated by the two rotations is closed under rescaling
to the right half. -/
theorem lift_mem {f g : F} (hf : Rot f) (hg : g ∈ RotSub f) : liftRight g ∈ RotSub f := by
  have h : RotSub f ≤ (RotSub f).comap liftRight := by
    apply (Subgroup.closure_le _).mpr
    have hu : f ∈ RotSub f := Subgroup.subset_closure (by simp)
    have hv : liftRight f ∈ RotSub f := Subgroup.subset_closure (by simp)
    intro x hx
    change liftRight x ∈ RotSub f
    rcases hx with hx|hx
    · rw [show x = f from hx]
      exact hv
    · have he : x = liftRight f := hx
      rw [he, lift_twice hf]
      exact (RotSub f).mul_mem ((RotSub f).mul_mem hu hv) ((RotSub f).inv_mem hu)
  exact h hg

private theorem aligned_le {a b : ℚ} (h : Aligned a b) : a ≤ b := by
  obtain ⟨k, m, rfl, rfl⟩ := h
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem right_aligned {a b : ℚ} (ha : 1/2 ≤ a) (hb : b ≤ 1) (h : Aligned a b) :
    Aligned (2*a-1) (2*b-1) := by
  obtain ⟨k, m, rfl, rfl⟩ := h
  cases m with
  | zero =>
    rw [pow_zero, div_one] at ha hb
    linarith
  | succ m =>
    have hk : 2^m ≤ k := by
      rw [le_div_iff₀ (by positivity), pow_succ] at ha
      have hx : (2 : ℚ)^m ≤ k := by linarith
      exact_mod_cast hx
    refine ⟨k-2^m, m, ?_, ?_⟩ <;>
      rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat, pow_succ] <;>
      field_simp
    ring

private theorem rotQ_right {x : ℚ} (hx : 1/2 ≤ x) : rotQ x = (x+1)/2 := by
  rw [rotQ, ite_eq_right (by linarith : ¬ x ≤ 1/4)]
  split <;> linarith

private theorem rotQ_middle {x : ℚ} (hx : 1/4 ≤ x) (hy : x ≤ 1/2) :
    rotQ x = x + 1/4 := by
  rw [rotQ, ite_eq_left hy]
  split <;> linarith

private theorem rotQ_left {x : ℚ} (hx : x ≤ 1/4) : rotQ x = 2*x :=
  ite_eq_left hx

private theorem aligned_fine {a b : ℚ} (h : Aligned a b)
    (hs : a = 0 → b ≤ 1/4) (ha : a < 1/2) :
    ∃ k m : ℕ, a = (k : ℚ) / 2^(m+2) ∧ b = ((k : ℚ)+1) / 2^(m+2) := by
  obtain ⟨k, m, rfl, rfl⟩ := h
  match m with
  | 0 =>
    have hk : (k : ℚ) < 1 := by norm_num at ha; linarith
    have hk' : k < 1 := by exact_mod_cast hk
    have h0 : k = 0 := by omega
    subst k
    norm_num at hs
  | 1 =>
    have hk : (k : ℚ) < 1 := by norm_num at ha; linarith
    have hk' : k < 1 := by exact_mod_cast hk
    have h0 : k = 0 := by omega
    subst k
    norm_num at hs
  | m+2 => exact ⟨k, m, rfl, rfl⟩

theorem rot_aligned {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : Aligned a b)
    (hs : a = 0 → b ≤ 1/4) :
    Aligned (rotQ a) (rotQ b) ∧
    ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
      rotQ (a + (b-a)*t) = rotQ a + (rotQ b - rotQ a)*t := by
  have hab := aligned_le h
  have ht (t : ℚ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
      a ≤ a + (b-a)*t ∧ a + (b-a)*t ≤ b := by
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr hab) h₀]
    · linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h₁)]
  by_cases hr : 1/2 ≤ a
  · rw [rotQ_right hr, rotQ_right (hr.trans hab)]
    constructor
    · obtain ⟨k, m, rfl, rfl⟩ := h
      refine ⟨k+2^m, m+1, ?_, ?_⟩ <;>
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ] <;>
        field_simp
      ring
    · intro t h₀ h₁
      rw [rotQ_right (hr.trans (ht t h₀ h₁).1)]
      ring
  obtain ⟨k, m, ha', hb'⟩ := aligned_fine h hs (lt_of_not_ge hr)
  by_cases hk : k < 2^m
  · have hq : (k : ℚ)+1 ≤ 2^m := by exact_mod_cast Nat.succ_le_of_lt hk
    have hl : b ≤ 1/4 := by
      rw [hb', div_le_iff₀ (by positivity), pow_add]
      linarith
    rw [rotQ_left (hab.trans hl), rotQ_left hl]
    constructor
    · refine ⟨k, m+1, ?_, ?_⟩
      · rw [ha', pow_succ]
        field_simp
      · rw [hb', pow_succ]
        field_simp
    · intro t h₀ h₁
      rw [rotQ_left ((ht t h₀ h₁).2.trans hl)]
      ring
  have hka : (2 : ℚ)^m ≤ k := by exact_mod_cast le_of_not_gt hk
  have hkb : k < 2*2^m := by
    have hx : (k : ℚ) < 2*2^m := by
      rw [not_le, ha', div_lt_iff₀ (by positivity), pow_add] at hr
      linarith
    exact_mod_cast hx
  have hkb' : (k : ℚ)+1 ≤ 2*2^m := by exact_mod_cast Nat.succ_le_of_lt hkb
  have hl : 1/4 ≤ a := by
    rw [ha', le_div_iff₀ (by positivity), pow_add]
    linarith
  have hu : b ≤ 1/2 := by
    rw [hb', div_le_iff₀ (by positivity), pow_add]
    linarith
  rw [rotQ_middle hl (hab.trans hu), rotQ_middle (hl.trans hab) hu]
  constructor
  · refine ⟨k+2^m, m+2, ?_, ?_⟩
    · rw [ha', Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      field_simp
      ring
    · rw [hb', Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      field_simp
      ring
  · intro t h₀ h₁
    obtain ⟨h₁', h₂'⟩ := ht t h₀ h₁
    rw [rotQ_middle (hl.trans h₁') (h₂'.trans hu)]
    ring

/-- Every dyadic rational becomes integral after multiplication by a sufficiently
large power of two. -/
theorem clear_denominator (x : D) : ∃ n : ℕ, ∃ z : ℤ, (x:ℚ) * 2^n = z := by
  obtain ⟨q,hq⟩ := x
  change ∃ n : ℕ, ∃ z : ℤ, q * 2^n = z
  induction hq using Subring.closure_induction with
  | mem q hq =>
    rw [Set.mem_singleton_iff] at hq
    exact ⟨1,1,by rw [hq]; norm_num⟩
  | zero => exact ⟨0,0,by simp⟩
  | one => exact ⟨0,1,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n,k,hk⟩ := ha
    obtain ⟨m,l,hl⟩ := hb
    refine ⟨n+m,k*2^m + l*2^n,?_⟩
    push_cast
    rw [pow_add,←hk,←hl]
    ring
  | neg a _ ha =>
    obtain ⟨n,k,hk⟩ := ha
    exact ⟨n,-k,by rw [neg_mul,hk,Int.cast_neg]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨n,k,hk⟩ := ha
    obtain ⟨m,l,hl⟩ := hb
    refine ⟨n+m,k*l,?_⟩
    rw [pow_add,Int.cast_mul,←hk,←hl]
    ring

private def depthOf (x : D) : ℕ := (clear_denominator x).choose

private theorem cleared_at (x : D) {N : ℕ} (hx : depthOf x ≤ N) :
    ∃ z : ℤ, (x:ℚ) * 2^N = z := by
  obtain ⟨a,ha⟩ : ∃ z : ℤ, (x:ℚ) * 2^(depthOf x) = z := (clear_denominator x).choose_spec
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hx
  refine ⟨a*2^m,by push_cast; rw [pow_add,← mul_assoc,ha]⟩

private def Piece (g : F) (a b : D) (k : ℤ) : Prop :=
  ∀ z : D, a ≤ z → z ≤ b →
    (g.val z:ℚ) - (g.val a:ℚ) = (2:ℚ)^k * ((z:ℚ) - (a:ℚ))

private def pieceSlope (g : F) (a b : D) : ℤ := by
  classical
  exact if h : ∃ k, Piece g a b k then h.choose else 0

private theorem piece_spec (g : F) (a b : D) (h : ∃ k, Piece g a b k) :
    Piece g a b (pieceSlope g a b) := by
  classical
  unfold pieceSlope
  rw [dite_eq_left h]
  exact h.choose_spec

private def meshNode (N i : ℕ) : D := (i:D) * powTwo (-(N:ℤ))

private theorem mesh_val (N i : ℕ) : (meshNode N i:ℚ) = (i:ℚ) / 2^N := by
  change ((i:D):ℚ) * (2:ℚ)^(-(N:ℤ)) = _
  rw [zpow_neg,zpow_natCast,div_eq_mul_inv (i:ℚ)]
  simp

private theorem mesh_mult (N i : ℕ) : (meshNode N i:ℚ)*2^N = i := by
  rw [mesh_val,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]

private theorem mesh_first (N : ℕ) : meshNode N 0 = 0 := by
  apply Subtype.ext
  rw [mesh_val]
  simp

private theorem mesh_last (N : ℕ) : meshNode N (2^N) = 1 := by
  apply Subtype.ext
  rw [mesh_val]
  push_cast
  rw [div_self (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))]

private theorem mesh_increasing (N : ℕ) : StrictMono (meshNode N) := by
  intro i j hij
  change (meshNode N i:ℚ) < (meshNode N j:ℚ)
  rw [mesh_val,mesh_val]
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (pow_pos (by norm_num) _)

private theorem mesh_avoids {N : ℕ} (i : ℕ) (t : D) (ht : depthOf t ≤ N) :
    ¬ (meshNode N i < t ∧ t < meshNode N (i+1)) := by
  obtain ⟨z,hz⟩ := cleared_at t ht
  rintro ⟨hx,hy⟩
  have hp : 0 < (2:ℚ)^N := pow_pos (by norm_num) _
  have hl : (meshNode N i:ℚ) * 2^N < (t:ℚ)*2^N := mul_lt_mul_of_pos_right hx hp
  have hr : (t:ℚ)*2^N < (meshNode N (i+1):ℚ) * 2^N := mul_lt_mul_of_pos_right hy hp
  rw [mesh_mult,hz] at hl
  rw [mesh_mult,hz] at hr
  have hz1 : (i:ℤ) < z := by exact_mod_cast hl
  have hz2 : z < (i:ℤ)+1 := by exact_mod_cast hr
  omega

/-- A grid interval with no marked point inside is contained in some
closed gap of the finite set of marked points. -/
private theorem enclosing_gap (s : Finset D) (h0 : (0:D) ∈ s) (h1 : (1:D) ∈ s)
    {x y : D} (hx : 0 ≤ x) (hy : y ≤ 1)
    (hfree : ∀ t ∈ s, ¬ (x < t ∧ t < y)) :
    ∃ a ∈ s, ∃ b ∈ s, a ≤ x ∧ y ≤ b ∧ ∀ t ∈ s, ¬ (a < t ∧ t < b) := by
  let u := s.filter (· ≤ x)
  let v := s.filter (y ≤ ·)
  have hu : u.Nonempty := ⟨0,mem_filter.mpr ⟨h0,hx⟩⟩
  have hv : v.Nonempty := ⟨1,mem_filter.mpr ⟨h1,hy⟩⟩
  have ha := mem_filter.mp (u.max'_mem hu)
  have hb := mem_filter.mp (v.min'_mem hv)
  refine ⟨_,ha.1,_,hb.1,ha.2,hb.2,fun t ht h => hfree t ht ⟨?_,?_⟩⟩
  · exact lt_of_not_ge fun hlo => h.1.not_ge (u.le_max' t (mem_filter.mpr ⟨ht,hlo⟩))
  · exact lt_of_not_ge fun hhi => h.2.not_ge (v.min'_le t (mem_filter.mpr ⟨ht,hhi⟩))

private theorem subspan {g : F} {a b x y : D} {k : ℤ} (h : Piece g a b k)
    (ha : a ≤ x) (hxy : x ≤ y) (hb : y ≤ b) :
    Span g (x:ℚ) (y:ℚ) (g.val x:ℚ) (g.val y:ℚ) := by
  have hle : (x:ℚ) ≤ (y:ℚ) := hxy
  intro z t ht0 ht1 he
  have hxz : x ≤ z := by
    change (x:ℚ) ≤ (z:ℚ)
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) ht0)
  have hzy : z ≤ y := by
    change (z:ℚ) ≤ (y:ℚ)
    rw [he]
    linarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr ht1)]
  have hz := h z (ha.trans hxz) (hzy.trans hb)
  have hx := h x ha (hxy.trans hb)
  have hy := h y (ha.trans hxy) hb
  rw [he] at hz
  linear_combination hz + (t-1) * hx - t * hy

/-- The scaled endpoints differ by one. Their integrality follows by
subtracting the value at the left endpoint of the larger affine piece. -/
private theorem aligned_image {g : F} {a b : D} {k : ℤ} {N i : ℕ} (h : Piece g a b k)
    (ha : a ≤ meshNode N i) (hb : meshNode N (i+1) ≤ b)
    (hden : depthOf a ≤ N) (hbound : depthOf (g.val a) + k.toNat ≤ N) :
    Aligned (g.val (meshNode N i):ℚ) (g.val (meshNode N (i+1)):ℚ) := by
  let m := ((N:ℤ) - k).toNat
  have hm : depthOf (g.val a) ≤ m := by dsimp [m]; omega
  have he : k + (m:ℤ) = N := by dsimp [m]; omega
  have hscale : (2:ℚ)^k * (2:ℚ)^m = (2:ℚ)^N := by
    rw [← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),he,zpow_natCast]
  obtain ⟨r,hr⟩ := cleared_at a hden
  obtain ⟨s,hs⟩ := cleared_at (g.val a) hm
  have scaled (j : ℕ) (hja : a ≤ meshNode N j) (hjb : meshNode N j ≤ b) :
      (g.val (meshNode N j):ℚ)*2^m = (s:ℚ) + j - r := by
    have hf := congrArg (· * (2:ℚ)^m) (h _ hja hjb)
    rw [sub_mul,hs,mul_right_comm ((2:ℚ)^k),hscale,mul_sub,mul_comm ((2:ℚ)^N),
      mul_comm ((2:ℚ)^N),mesh_mult,hr] at hf
    linarith
  have hxy := (mesh_increasing N (Nat.lt_succ_self i)).le
  have hl := scaled i ha (hxy.trans hb)
  have hu := scaled (i+1) (ha.trans hxy) hb
  have hx : 0 ≤ meshNode N i := by
    rw [←mesh_first N]
    exact (mesh_increasing N).monotone (Nat.zero_le _)
  have hy : 0 ≤ (g.val (meshNode N i):ℚ) :=
    show (0:D) ≤ _ from (fixes_zero g).ge.trans (g.val.monotone hx)
  have hp : (0:ℚ) < 2^m := pow_pos (by norm_num) _
  have hn : 0 ≤ s + (i:ℤ) - r := by
    have hpos := mul_nonneg hy hp.le
    rw [hl] at hpos
    exact_mod_cast hpos
  let l := (s + (i:ℤ) - r).toNat
  have hcast : (l:ℚ) = (s:ℚ) + i - r := by
    have hl' : (l:ℤ) = s + (i:ℤ) - r := Int.toNat_of_nonneg hn
    exact_mod_cast hl'
  refine ⟨l,m,(eq_div_iff hp.ne').mpr (hl.trans hcast.symm),(eq_div_iff hp.ne').mpr ?_⟩
  rw [hcast,hu,Nat.cast_add,Nat.cast_one]
  ring

/-- Every element of Thompson's group admits a uniform domain subdivision
whose image intervals are aligned dyadic intervals. -/
theorem aligned_partition (g : F) :
    ∃ (N : ℕ) (y : ℕ → ℚ), y 0 = 0 ∧ y (2^N) = 1 ∧
    ∀ i : ℕ, i < 2^N → Aligned (y i) (y (i+1)) ∧
      Span g ((i : ℚ)/2^N) (((i : ℚ)+1)/2^N) (y i) (y (i+1)) := by
  obtain ⟨s,hs⟩ := g.property.1
  let t := insert (0:D) (insert 1 s)
  have h0 : (0:D) ∈ t := mem_insert_self ..
  have h1 : (1:D) ∈ t := mem_insert_of_mem (mem_insert_self ..)
  let bound (a b : D) := depthOf (g.val a) + (pieceSlope g a b).toNat
  let N := max (t.sup depthOf) (t.sup (fun a => t.sup (bound a)))
  have hden (a : D) (ha : a ∈ t) : depthOf a ≤ N :=
    (Finset.le_sup (f := depthOf) ha).trans (le_max_left ..)
  have hbound (a b : D) (ha : a ∈ t) (hb : b ∈ t) : bound a b ≤ N :=
    (Finset.le_sup (f := bound a) hb).trans
      ((Finset.le_sup (f := fun c => t.sup (bound c)) ha).trans (le_max_right ..))
  refine ⟨N, fun i => (g.val (meshNode N i):ℚ),?_,?_,?_⟩
  · dsimp only
    rw [mesh_first,fixes_zero]
    rfl
  · dsimp only
    rw [mesh_last,fixes_one]
    rfl
  intro i hi
  have hx : 0 ≤ meshNode N i := by
    rw [←mesh_first N]
    exact (mesh_increasing N).monotone (Nat.zero_le _)
  have hy : meshNode N (i+1) ≤ 1 := by
    rw [←mesh_last N]
    exact (mesh_increasing N).monotone hi
  have hxy := mesh_increasing N (Nat.lt_succ_self i)
  obtain ⟨a,ha,b,hb,hax,hyb,hgap⟩ :=
    enclosing_gap t h0 h1 hx hy (fun u hu => mesh_avoids i u (hden _ hu))
  have hp := piece_spec g a b (hs a b (hax.trans_lt (hxy.trans_le hyb))
    (fun u hu => hgap u (mem_insert_of_mem (mem_insert_of_mem hu))))
  refine ⟨aligned_image hp hax hyb (hden _ ha) (hbound _ _ ha hb),?_⟩
  have hspan := subspan hp hax hxy.le hyb
  rw [mesh_val, mesh_val, Nat.cast_succ] at hspan
  exact hspan

private theorem rot_eval {f : F} (hf : Rot f) (x : D) (h0 : (0:ℚ) ≤ x) (h1 : (x:ℚ) ≤ 1) :
    (f.val x : ℚ) = rotQ x := by
  unfold rotQ
  split
  next h =>
    rw [hf.1 x (4*x) (by linarith) (by linarith) (by ring)]
    ring
  next h =>
    split
    next h' =>
      rw [hf.2.1 x (4*x-1) (by linarith) (by linarith) (by ring)]
      ring
    next h' =>
      rw [hf.2.2 x (2*x-1) (by linarith) (by linarith) (by ring)]
      ring

private def Mesh (n : ℕ) (y : ℕ → ℚ) : Prop :=
  y 0 = 0 ∧ y n = 1 ∧ ∀ i < n, Aligned (y i) (y (i+1))

private theorem grows {a b : ℚ} (h : Aligned a b) : a < b := by
  obtain ⟨k,m,rfl,rfl⟩ := h
  exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < 2^m)).mpr (by linarith)

private theorem mesh_mono {y : ℕ → ℚ} (h : Mesh n y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    y i ≤ y j := by
  induction hij with
  | refl => exact le_rfl
  | step e ih => exact (ih (by omega)).trans (grows (h.2.2 _ (by omega))).le

private theorem span_comp {f g : F} {a b c d e k : ℚ}
    (hg : Span g a b c d) (hf : Span f c d e k) : Span (f*g) a b e k :=
  fun x t h ht hx => hf (g.val x) t h ht (hg x t h ht hx)

private theorem normalize_first {f : F} (hf : Rot f) (n : ℕ) (y : ℕ → ℚ)
    (h : Mesh (n+2) y) :
    ∃ (u : F) (z : ℕ → ℚ), u ∈ RotSub f ∧ Mesh (n+2) z ∧ z 1 = 1/2 ∧
      ∀ i < n+2, Span u (y i) (y (i+1)) (z i) (z (i+1)) := by
  have hy : ∃ k : ℕ, y 1 = 1/(2:ℚ)^(k+1) := by
    obtain ⟨k,m,he,he'⟩ := h.2.2 0 (by omega)
    rw [h.1,eq_div_iff (by positivity),zero_mul] at he
    rw [zero_add,← he,zero_add] at he'
    cases m with
    | zero =>
      have h1 := grows (h.2.2 1 (by omega))
      have h2 := mesh_mono h (i:=2) (j:=n+2) (by omega) le_rfl
      rw [h.2.1] at h2
      norm_num at he'
      linarith
    | succ m => exact ⟨m,he'⟩
  obtain ⟨k,hk⟩ := hy
  induction k generalizing y with
  | zero =>
    refine ⟨1,y,(RotSub f).one_mem,h,by simpa using hk,?_⟩
    exact fun _ _ _ _ _ _ hx => hx
  | succ k ih =>
    let z := rotQ ∘ y
    have small : y 1 ≤ 1/4 := by
      rw [hk]
      apply one_div_le_one_div_of_le (by norm_num)
      have hh : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
      rw [pow_succ, pow_succ]
      linarith
    have aux (i) (hi : i < n+2) : Aligned (z i) (z (i+1)) ∧
        Span f (y i) (y (i+1)) (z i) (z (i+1)) := by
      have h0 : 0 ≤ y i := h.1 ▸ mesh_mono h (Nat.zero_le i) hi.le
      have h1 : y (i+1) ≤ 1 := h.2.1 ▸ mesh_mono h (j:=n+2) hi le_rfl
      have hs : y i = 0 → y (i+1) ≤ 1/4 := by
        intro he
        by_cases hh : i = 0
        · subst i; exact small
        have h2 := mesh_mono h (i:=1) (j:=i) (by omega) hi.le
        have h3 := grows (h.2.2 0 (by omega))
        rw [h.1] at h3
        linarith
      obtain ⟨ha,hb⟩ := rot_aligned h0 h1 (h.2.2 _ hi) hs
      refine ⟨ha,fun x t ht ht' hx => ?_⟩
      have ht0 := grows (h.2.2 _ hi)
      rw [rot_eval hf x (by nlinarith) (by nlinarith),hx]
      exact hb t ht ht'
    have hm : Mesh (n+2) z := by
      refine ⟨?_,?_,fun i hi => (aux i hi).1⟩
      · simp [z,h.1,rotQ]
      · norm_num [z,h.2.1,rotQ]
    have he : z 1 = 1 / 2 ^ (k+1) := by
      change rotQ (y 1) = _
      rw [rotQ,ite_eq_left small,hk,pow_succ _ (k+1)]
      ring
    obtain ⟨u,w,hu,hw,hw1,hs⟩ := ih z hm he
    exact ⟨u*f,w,(RotSub f).mul_mem hu (Subgroup.subset_closure (by simp)),hw,hw1,
      fun i hi => span_comp (aux i hi).2 (hs i hi)⟩

/-- A canonical partition obtained by repeatedly bisecting the last interval. -/
private def comb (n i : ℕ) : ℚ := if i < n then 1 - (1/2:ℚ)^i else 1

private theorem comb_succ (n i : ℕ) : comb (n+1) (i+1) = (1+comb n i)/2 := by
  unfold comb
  split <;> split <;> first | omega | ring

/-- The two rotations take every standard binary partition to the same
right comb, acting affinely on each of the original intervals. -/
private theorem normalize {f : F} (hf : Rot f) (n : ℕ) (y : ℕ → ℚ)
    (h : Mesh (n+1) y) :
    ∃ u ∈ RotSub f, ∀ i < n+1, Span u (y i) (y (i+1)) (comb (n+1) i) (comb (n+1) (i+1)) := by
  induction n generalizing y with
  | zero =>
    refine ⟨1,(RotSub f).one_mem,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    have h1 : y 1 = 1 := h.2.1
    norm_num [comb,h.1,h1]
    exact fun _ _ _ _ hx => hx
  | succ n ih =>
    obtain ⟨u,z,hu,hz,hz1,huz⟩ := normalize_first hf n y h
    let w := fun i => 2*z (i+1)-1
    have hw : Mesh (n+1) w := by
      refine ⟨by norm_num [w,hz1],by norm_num [w,hz.2.1],?_⟩
      intro i hi
      apply right_aligned _ _ (hz.2.2 _ (by omega))
      · rw [← hz1]
        exact mesh_mono hz (by omega) (by omega)
      · exact (mesh_mono hz (j:=n+2) (by omega) le_rfl).trans hz.2.1.le
    obtain ⟨v,hv,hs⟩ := ih w hw
    refine ⟨liftRight v * u,(RotSub f).mul_mem (lift_mem hf hv) hu,?_⟩
    intro i hi
    apply span_comp (huz i hi)
    cases i with
    | zero =>
      have c0 : comb (n+2) 0 = 0 := by simp [comb]
      have c1 : comb (n+2) 1 = 1/2 := by
        rw [comb,ite_eq_left (by omega)]
        norm_num
      rw [hz.1,hz1,c0,c1]
      intro x t ht ht' hx
      rw [lift_left v x (by linarith)]
      exact hx
    | succ i =>
      have he (j : ℕ) : (1+w j)/2 = z (j+1) := by unfold w; ring
      rw [comb_succ,comb_succ,← he i,← he (i+1)]
      exact lift_span (hs i (by omega))

private theorem grid_witness {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (N : ℕ) :
    ∃ i : ℕ, i < 2^N ∧ ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      x = (i:ℚ)/2^N + (((i:ℚ)+1)/2^N - (i:ℚ)/2^N)*t := by
  have grid (k : ℕ) (hk : 0 < k) (u : ℚ) (hu : 0 ≤ u) (hu' : u ≤ k) :
      ∃ i : ℕ, i < k ∧ (i:ℚ) ≤ u ∧ u ≤ (i:ℚ)+1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : (k:ℚ) ≤ u
      · exact ⟨k,by omega,h,by simpa using hu'⟩
      have hk' : 0 < k := Nat.pos_of_ne_zero (by intro he; subst k; simp [hu] at h)
      obtain ⟨i,hi,ha,hb⟩ := ih hk' (le_of_not_ge h)
      exact ⟨i,by omega,ha,hb⟩
  have hpos : 0 < (2:ℚ)^N := by positivity
  obtain ⟨i,hi,ha,hb⟩ := grid (2^N) (by positivity) (x*2^N) (mul_nonneg h0 hpos.le)
    (by push_cast; nlinarith)
  refine ⟨i,hi,x*2^N-i,by linarith,by linarith,?_⟩
  have eq : x * 2^N / 2^N = x := mul_div_cancel_right₀ x hpos.ne'
  calc
    _ = x * 2^N / 2^N := eq.symm
    _ = _ := by ring

private theorem generated_by_rotation {f : F} (hf : Rot f) (g : F) : g ∈ RotSub f := by
  obtain ⟨N,y,h0,h1,hp⟩ := aligned_partition g
  let x := fun i : ℕ => (i:ℚ)/2^N
  have mx : Mesh (2^N) x := by
    refine ⟨by simp [x], by simp [x],fun i _ => ⟨i,N,rfl,?_⟩⟩
    simp [x]
  have my : Mesh (2^N) y := ⟨h0,h1,fun i hi => (hp i hi).1⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^N ≠ 0)
  rw [hn] at mx my
  obtain ⟨u,hu,hs⟩ := normalize hf n x mx
  obtain ⟨v,hv,ht⟩ := normalize hf n y my
  have e : v * g = u := by
    apply Subtype.ext
    apply OrderIso.ext
    funext t
    by_cases h : t ≤ 0 ∨ 1 ≤ t
    · exact ((v*g).property.2 _ h).trans (u.property.2 _ h).symm
    push Not at h
    obtain ⟨i,hi,a,ha,hb,he⟩ := grid_witness (x:=t) h.1.le h.2.le N
    have hi' : i < n+1 := by omega
    have hg : Span g (x i) (x (i+1)) (y i) (y (i+1)) := by simpa [x] using (hp i hi).2
    have he' : (t:ℚ) = x i + (x (i+1) - x i)*a := by simpa [x] using he
    apply Subtype.ext
    exact (span_comp hg (ht i hi') t a ha hb he').trans (hs i hi' t a ha hb he').symm
  rw [show g = v⁻¹ * u by rw [←e,inv_mul_cancel_left]]
  exact (RotSub f).mul_mem ((RotSub f).inv_mem hv) hu

/-- The rotation and its rescaling on the right half generate the whole group. -/
theorem two_generators : ∃ a b : F, Subgroup.closure ({a,b} : Set F) = ⊤ := by
  obtain ⟨f,hf⟩ := rotation
  exact ⟨f,liftRight f,top_unique (fun g _ => generated_by_rotation hf g)⟩

theorem fg : Group.FG F := by
  obtain ⟨a,b,h⟩ := two_generators
  exact Group.fg_iff.mpr ⟨{a,b},h,(Set.finite_singleton _).insert _⟩

end DyadicAction

section FiniteGeneration
open SemidirectProduct

/-- Generate a semidirect product by the acting group together with
one letter per color. Equal colors are required to imply conjugacy
under the given action. -/
private theorem finite_semidirect {N : Type} [Group N] [Group.FG H]
    (φ : H →* MulAut N) (gen : V → N)
    (hg : ∀ P : Subgroup N, (∀ x, gen x ∈ P) → ∀ n, n ∈ P)
    (ho : Few (fun x y => ∃ g : H, φ g (gen x) = gen y)) :
    Group.FG (N ⋊[φ] H) := by
  obtain ⟨S,hS,hgen⟩ := Group.exists_finite_of_isMulFG H
  obtain ⟨k,c,hc⟩ := ho
  let reps : Set.range c → V := fun i => i.property.choose
  let left : N →* N ⋊[φ] H := inl
  let right : H →* N ⋊[φ] H := inr
  let rep (i : Set.range c) := left (gen (reps i))
  let T := (right '' S) ∪ Set.range rep
  refine Group.isMulFG_iff_finite.mpr ⟨T,(hS.image right).union (Set.finite_range _),?_⟩
  let P := Subgroup.closure T
  have hr : ∀ g, right g ∈ P := by
    have hle : Subgroup.closure S ≤ P.comap right := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      exact Subgroup.subset_closure (Set.mem_union_left _ ⟨g,hg,rfl⟩ : right g ∈ T)
    rw [hgen] at hle
    exact fun g => hle (Subgroup.mem_top g)
  have hl : ∀ n, left n ∈ P := by
    apply hg (P.comap left)
    intro y
    let i : Set.range c := ⟨c y,y,rfl⟩
    obtain ⟨g,hg⟩ := hc (reps i) y i.property.choose_spec
    have hrep : left (gen (reps i)) ∈ P :=
      Subgroup.subset_closure (Set.mem_union_right _ ⟨i,rfl⟩ : rep i ∈ T)
    change (inl (gen y) : N ⋊[φ] H) ∈ P
    rw [← hg, inl_aut]
    exact P.mul_mem (P.mul_mem (hr g) hrep) (hr g⁻¹)
  apply top_unique
  intro x _
  exact (inl_left_mul_inr_right x) ▸ P.mul_mem (hl x.left) (hr x.right)

/-- Single-vertex orbit finiteness suffices for the Artin group extension. -/
theorem productGroup_fg [Group.FG H] (L : GraphAction H V)
    (ho : OrbitTest L ⊤ 1) : Group.FG (ProductGroup L) := by
  refine finite_semidirect (artinAction L) (letter L)
    (fun P => PresentedGroup.generated_by (relations L) P) ?_
  let singletonClique (x : V) : Cliques L 1 :=
    ⟨fun _ => x,fun i j h => False.elim (h (Subsingleton.elim i j))⟩
  obtain ⟨k,c,hc⟩ := ho 1 le_rfl
  refine ⟨k,fun x => c (singletonClique x),fun x y e => ?_⟩
  obtain ⟨g,_,hg⟩ := hc _ _ e
  exact ⟨g,(perm_letter L g x).trans (congrArg (letter L) (hg 0))⟩

/-- The endpoint lamps require only finitely many single-point orbits. -/
theorem wreath_fg [Group.FG U] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) : Group.FG (Wreath A) := by
  let gen : X → Multiplicative (X →₀ ℤ) := fun x => Multiplicative.ofAdd (Finsupp.single x 1)
  apply finite_semidirect (gauges A) gen
  · intro P h n
    have hall : ∀ f : X →₀ ℤ, Multiplicative.ofAdd f ∈ P := by
      intro f
      induction f using Finsupp.induction with
      | zero => exact P.one_mem
      | single_add x b f _ _ ih =>
        have hs : b • Finsupp.single x (1 : ℤ) = Finsupp.single x b := by
          rw [Finsupp.smul_single,zsmul_eq_mul,mul_one,Int.cast_id]
        rw [← hs]
        exact P.mul_mem (P.zpow_mem (h x) b) ih
    exact hall n.toAdd
  · obtain ⟨k,c,hc⟩ := hp 1
    let diag (x : X) : (Fin 1 → X) × (Fin 1 → X) := (fun _ => x,fun _ => x)
    refine ⟨k,fun x => c (diag x),fun x y e => ?_⟩
    obtain ⟨_,⟨g,rfl⟩,hg,_⟩ := hc _ _ e
    refine ⟨g,?_⟩
    apply congrArg Multiplicative.ofAdd
    change Finsupp.domCongr (A.go g).toEquiv (Finsupp.single x (1 : ℤ)) = Finsupp.single y 1
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
    exact congrArg (fun z => Finsupp.single z (1 : ℤ)) (hg 0)

/-- Every translation sublattice gives a finitely generated acting subgroup. -/
theorem over_fg [Group.FG U] (A : OrderAction U X) (hp : Oligo (Set.range A.go))
    (D : AddSubgroup (Vec d)) : Group.FG (over A D) := by
  have hw := wreath_fg A hp
  have hd : IsAddFG D := D.fg_toIntSubmodule_iff.mp .of_finite
  have hD : IsMulFG (D.toSubgroup) := D.fg_iff_mul_fg.mp hd
  have he : over A D = (⊤ : Subgroup (Wreath A)).prod D.toSubgroup := by
    ext g
    exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  rw [he]
  infer_instance

theorem preimage_fg (L : GraphAction H V) (K : Subgroup H)
    (hk : Group.FG K) (ho : OrbitTest L K 1) : Group.FG (preimageGroup L K) := by
  apply (isMulFG_congr (restrictEquiv L K)).mp
  exact productGroup_fg (onSubgroup L K) ((restrictOrbits L K 1).mpr ho)

/-- The whole ambient group is finitely generated. -/
theorem ambient_fg [Group.FG U] (A : OrderAction U X) (hd : 0 < d)
    (hp : Oligo (Set.range A.go)) : Group.FG (Ambient A d) := by
  have hw := wreath_fg A hp
  have ha : Group.FG (Actors A d) := by infer_instance
  apply productGroup_fg
  have he : (⊤ : Subgroup (Actors A d)) = over A ⊤ := by
    ext; exact iff_of_true trivial trivial
  rw [he,action_test A hd]
  apply finite_of_avoids hp
  intro v hv _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact ⟨step (i,false),trivial,by simpa [pair,step,mul_ite] using hi⟩

/-- Finite generation of every primitive kernel above the weight-one
threshold. The arithmetic avoidance condition does not depend on X. -/
theorem kernel_fg [Group.FG U] (A : OrderAction U X) (hd : 0 < d)
    (hp : Oligo (Set.range A.go)) {v : Vec d} (hv : Primitive v) (hw : 1 < weight v) :
    Group.FG (character A v).ker := by
  change Group.FG (preimageGroup (arrows A d) (coord A v).ker)
  rw [coord_kernel]
  apply preimage_fg _ _ (over_fg A hp _)
  rw [action_test A hd]
  apply finite_of_avoids hp
  have hq := full_order_oligo (X:=ℚ)
  exact (orbit_threshold hq (perp v) 1).mp ((primitive_threshold hq hv 1).mpr hw)
end FiniteGeneration

namespace Resolution

/-- A connected right Cayley graph with finitely many labels (ignoring edge directions)
gives a resolution finite through degree one. Here connectivity is expressed
by induction on vertices along the edges g -- g*s. -/
theorem fp_one_of_cayley (J : Type) [Monoid J] (R : Type) [CommRing R]
    (S : Set J) (hs : S.Finite)
    (hc : ∀ P : J → Prop, P 1 → (∀ g s, s ∈ S → (P g ↔ P (g*s))) → ∀ g, P g) :
    TypeFP J R 1 := by
  classical
  let := hs.fintype
  let k := Fintype.card S
  let t : Fin k ≃ S := (Fintype.equivFin S).symm
  let ε : Free J R 1 →ₗ[R] R := Finsupp.lsum R (fun _ => LinearMap.id)
  have hε (i : J × Fin 1) (a : R) : ε (Finsupp.single i a) = a := by
    simp only [ε, Finsupp.lsum_single, LinearMap.id_apply]
  have ha {n : ℕ} (g : J) (i : J × Fin n) (a : R) :
      act g (Finsupp.single i a) = Finsupp.single (g * i.1, i.2) a := by
    rw [act, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let p : Cover (fun _ : J => (LinearMap.id : R →ₗ[R] R)) :=
    { rank := 1
      proj := ε
      onto := fun a => ⟨Finsupp.single (1,0) a, hε _ _⟩
      equiv := by
        intro g w
        have he : ε.comp (act g) = ε := by
          apply Finsupp.lhom_ext
          intro i a
          rw [LinearMap.comp_apply, ha, hε, hε]
        exact DFunLike.congr_fun he w }
  let bdy : Free J R k →ₗ[R] Free J R 1 :=
    Finsupp.lmapDomain R R (fun i : J × Fin k => (i.1 * (t i.2).val, (0 : Fin 1))) -
    Finsupp.lmapDomain R R (fun i : J × Fin k => (i.1, (0 : Fin 1)))
  have hbdy (g : J) (i : Fin k) (a : R) :
      bdy (Finsupp.single (g,i) a) =
        Finsupp.single (g * (t i).val,0) a - Finsupp.single (g,0) a := by
    simp only [bdy, LinearMap.sub_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hker (w : Free J R k) : bdy w ∈ p.proj.ker := by
    have he : ε.comp bdy = 0 := by
      apply Finsupp.lhom_ext
      rintro ⟨g,i⟩ a
      rw [LinearMap.comp_apply, hbdy, map_sub, hε, hε, sub_self, LinearMap.zero_apply]
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun he w)
  have htranslate (g : J) : bdy.comp (act g) = (act g).comp bdy := by
    apply Finsupp.lhom_ext
    rintro ⟨u,i⟩ a
    simp only [LinearMap.comp_apply, ha, hbdy, map_sub, mul_assoc]
  -- Telescoping along paths gives every difference from the origin.
  have hdiff (a : R) (g : J) :
      Finsupp.single (g,0) a - Finsupp.single (1,0) a ∈ bdy.range := by
    apply hc (fun u => Finsupp.single (u,0) a - Finsupp.single (1,0) a ∈ bdy.range)
    · rw [sub_self]
      exact bdy.range.zero_mem
    intro u s h
    obtain ⟨i, hi⟩ := t.surjective (⟨s,h⟩ : S)
    have he : Finsupp.single (u*s,0) a - Finsupp.single (u,0) a ∈ bdy.range := by
      refine LinearMap.mem_range.mpr ⟨Finsupp.single (u,i) a, ?_⟩
      rw [hbdy, hi]
    constructor
    · intro hu
      have hh := bdy.range.add_mem he hu
      rwa [sub_add_sub_cancel] at hh
    · intro hu
      have hh := bdy.range.add_mem (bdy.range.neg_mem he) hu
      rwa [neg_sub, sub_add_sub_cancel] at hh
  have hall (w : Free J R 1) :
      w - Finsupp.single (1,0) (ε w) ∈ bdy.range := by
    induction w using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, Finsupp.single_zero, sub_zero]
      exact bdy.range.zero_mem
    | add u v hu hv =>
      rw [map_add, Finsupp.single_add, add_sub_add_comm]
      exact bdy.range.add_mem hu hv
    | single i a =>
      obtain ⟨g,j⟩ := i
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj, hε]
      exact hdiff a g
  refine ⟨p, ⟨{ rank := k, proj := bdy.codRestrict _ hker, onto := ?_, equiv := ?_ }⟩⟩
  · rintro ⟨w,hw⟩
    have he : ε w = 0 := LinearMap.mem_ker.mp hw
    have hh := hall w
    rw [he, Finsupp.single_zero, sub_zero] at hh
    obtain ⟨u,hu⟩ := LinearMap.mem_range.mp hh
    exact ⟨u, Subtype.ext hu⟩
  · intro g w
    exact Subtype.ext (DFunLike.congr_fun (htranslate g) w)

/-- Finite group generation implies type FP₁ over any commutative ring. -/
theorem fp_one_of_fg (J : Type) [Group J] [Group.FG J] (R : Type) [CommRing R] :
    TypeFP J R 1 := by
  obtain ⟨S,hS,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG J)
  apply fp_one_of_cayley J R S hs
  intro P h1 hstep x
  have hx : x ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top _
  have h : ∀ g, P g ↔ P (g*x) := by
    induction hx using Subgroup.closure_induction with
    | mem s hs => exact fun g => hstep g s hs
    | one => simp
    | mul a b _ _ ha hb =>
      intro g
      rw [← mul_assoc]
      exact (ha g).trans (hb (g*a))
    | inv a _ ha =>
      intro g
      simpa only [inv_mul_cancel_right] using (ha (g*a⁻¹)).symm
  simpa only [one_mul] using (h 1).mp h1

/-- A central positive element makes the character monoid connected by
undirected right multiplication by a finite set. Raise each group generator
by a central power. Intermediate products can be raised independently. -/
theorem center_connected (J : Type) [Group J] [Group.FG J] (χ : J → ℝ)
    (hc : RealCharacter J χ) (hcpos : ∃ z, 0 < χ z ∧ ∀ g, Commute z g) :
    ∃ S : Set (nonnegative χ hc), S.Finite ∧
      ∀ P : (nonnegative χ hc) → Prop, P 1 →
        (∀ g s, s ∈ S → (P g ↔ P (g*s))) → ∀ g, P g := by
  obtain ⟨z,hz,hcZ⟩ := hcpos
  obtain ⟨T,hgen,ht⟩ := Group.fg_iff.mp (inferInstance : Group.FG J)
  have hp (n : ℕ) : χ (z^n) = (n : ℝ) * χ z := by
    induction n with
    | zero =>
      have h := hc.1 1 1
      rw [one_mul] at h
      rw [pow_zero,Nat.cast_zero,zero_mul]
      linarith
    | succ n ih =>
      rw [pow_succ,hc.1,ih,Nat.cast_succ,add_mul,one_mul]
  have hr (g : J) : ∃ n : ℕ, g * z^n ∈ nonnegative χ hc := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-χ g / χ z)
    refine ⟨n,?_⟩
    change 0 ≤ χ (g * z^n)
    rw [hc.1,hp]
    linarith [(div_lt_iff₀ hz).mp hn]
  choose e he using hr
  let lift (g : J) : nonnegative χ hc := ⟨g * z^(e g), he g⟩
  let Z : nonnegative χ hc := ⟨z,hz.le⟩
  refine ⟨insert Z (lift '' T),(ht.image lift).insert _,?_⟩
  intro P h1 hs
  have hpz (x : nonnegative χ hc) (n : ℕ) : P x ↔ P (x * Z^n) := by
    induction n with
    | zero => rw [pow_zero,mul_one]
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      exact ih.trans (hs _ _ (Set.mem_insert _ _))
  have coeZ (n : ℕ) : (Z^n).val = z^n :=
    map_pow (nonnegative χ hc).subtype Z n
  have hi (g : J) (hg : g ∈ Subgroup.closure T) :
      ∀ (x y : nonnegative χ hc) (n : ℕ), x.val * g * z^n = y.val → (P x ↔ P y) := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      intro x y n h
      have H : x * lift g * Z^n = y * Z^(e g) := by
        apply Subtype.ext
        simp only [Submonoid.coe_mul, coeZ]
        change x.val * (g * z^(e g)) * z^n = y.val * z^(e g)
        rw [← h, ← mul_assoc, mul_assoc, ((hcZ (z^n)).pow_left (e g)).eq, ← mul_assoc]
      have H' := (hs x (lift g) (Set.mem_insert_of_mem _ ⟨g,hg,rfl⟩)).trans (hpz _ n)
      rw [H] at H'
      exact H'.trans (hpz _ _).symm
    | one =>
      intro x y n h
      have H : x * Z^n = y := by
        apply Subtype.ext
        rw [Submonoid.coe_mul,coeZ]
        simpa using h
      rw [← H]
      exact hpz _ _
    | mul g h _ _ ig ih =>
      intro x y n H
      let u := lift (x.val * g)
      have H' : u.val * h * z^n = (y * Z^(e (x.val*g))).val := by
        rw [Submonoid.coe_mul,coeZ,← H]
        change x.val * g * z^(e (x.val * g)) * h * z^n = _
        rw [mul_assoc (x.val*g), ((hcZ h).pow_left _).eq, ← mul_assoc, mul_assoc,
          ((hcZ (z^n)).pow_left _).eq, ← mul_assoc, mul_assoc x.val g h]
      exact ((ig x u _ rfl).trans (ih _ _ _ H')).trans (hpz _ _).symm
    | inv g _ ig =>
      intro x y n H
      have H' : y.val * g * z^0 = (x * Z^n).val := by
        rw [Submonoid.coe_mul,coeZ,← H,pow_zero,mul_one,mul_assoc,((hcZ g).pow_left n).eq,
          ← mul_assoc,inv_mul_cancel_right]
      exact (hpz x n).trans (ig y _ 0 H').symm
  intro g
  have hg : g.val ∈ Subgroup.closure T := by rw [hgen]; exact Subgroup.mem_top _
  exact (hi _ hg 1 g 0 (by simp)).mp h1

/-- A nonzero character on a vertex stabilizer allows a given transporter
to be replaced by one of nonnegative height. -/
private theorem positive_vertex_orbits (L : GraphAction H V) (χ : H → ℝ)
    (hc : RealCharacter H χ) (ho : OrbitTest L ⊤ 1)
    (hs : ∀ v : V, ∃ g : H, L.act g v = v ∧ χ g ≠ 0) :
    Few (fun x y => ∃ g : nonnegative χ hc, L.act g.val x = y) := by
  have h1 : χ 1 = 0 := by
    have h := hc.1 1 1
    rw [one_mul] at h
    linarith
  have pos (x : V) : ∃ t : H, L.act t x = x ∧ 0 < χ t := by
    obtain ⟨t,ht,hn⟩ := hs x
    rcases lt_or_gt_of_ne hn with h|h
    · refine ⟨t⁻¹,?_,?_⟩
      · calc
          L.act t⁻¹ x = L.act t⁻¹ (L.act t x) := congrArg _ ht.symm
          _ = x := by rw [← L.mul,inv_mul_cancel,L.one]
      · have hh := hc.1 t⁻¹ t
        rw [inv_mul_cancel,h1] at hh
        linarith
    · exact ⟨t,ht,h⟩
  let vertexClique (x : V) : Cliques L 1 :=
    ⟨fun _ => x,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨k,c,hc'⟩ := ho 1 le_rfl
  refine ⟨k,fun x => c (vertexClique x),fun x y e => ?_⟩
  obtain ⟨g,_,hg⟩ := hc' _ _ e
  obtain ⟨t,ht,hpos⟩ := pos x
  have fix (n : ℕ) : L.act (t^n) x = x := by
    induction n with
    | zero => rw [pow_zero,L.one]
    | succ n ih => rw [pow_succ,L.mul,ht,ih]
  have height (n : ℕ) : χ (t^n) = n * χ t := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ,hc.1,ih,Nat.cast_succ,add_mul,one_mul]
  obtain ⟨n,hn⟩ := exists_nat_gt (-χ g / χ t)
  have hl := (div_lt_iff₀ hpos).mp hn
  refine ⟨⟨g * t^n, ?_⟩, ?_⟩
  · change 0 ≤ χ (g * t^n)
    rw [hc.1,height]
    linarith
  · change L.act (g * t^n) x = y
    rw [L.mul,fix]
    exact hg 0

/-- If a predicate on the Artin group is unchanged by right multiplication
by every vertex generator, it is unchanged on the whole group. -/
private theorem vertex_connected (L : GraphAction H V) (P : RAAG L → Prop)
    (h1 : P 1) (hf : ∀ a v, P a ↔ P (a * letter L v)) : ∀ a, P a := by
  let B : Subgroup (RAAG L) := {
    carrier := {b | ∀ a, P a ↔ P (a * b)}
    one_mem' := fun a => by simp
    mul_mem' := by
      intro b c hb hc a
      rw [← mul_assoc]
      exact (hb a).trans (hc (a*b))
    inv_mem' := by
      intro b hb a
      have he := hb (a*b⁻¹)
      rw [inv_mul_cancel_right] at he
      exact he.symm }
  intro a
  have h : a ∈ B := PresentedGroup.generated_by (relations L) B (fun v b => hf b v) a
  simpa using (h 1).mp h1

/-- Degree-one homological Sigma criterion for characters on the acting
factor. A positive central element connects that factor, and nonzero
stabilizer values allow all vertex edges to be reached from finitely
many representatives without descending below height zero. -/
theorem sigma_one_graph [Group.FG H] (L : GraphAction H V) (χ : H → ℝ)
    (hc : RealCharacter H χ) (ho : OrbitTest L ⊤ 1)
    (hs : ∀ v : V, ∃ g : H, L.act g v = v ∧ χ g ≠ 0)
    (hz : ∃ z : H, 0 < χ z ∧ ∀ g : H, Commute z g)
    (R : Type) [CommRing R] :
    HomSigma (ProductGroup L) R (fun g => χ g.right) 1 := by
  let ψ (g : ProductGroup L) := χ g.right
  have hψ : RealCharacter (ProductGroup L) ψ := by
    obtain ⟨h,hh⟩ := hc.2
    exact ⟨fun a b => hc.1 a.right b.right,⟨1,h⟩,hh⟩
  obtain ⟨S,hS,hconn⟩ := center_connected H χ hc hz
  obtain ⟨k,c,hc'⟩ := positive_vertex_orbits L χ hc ho hs
  let pairG (a : RAAG L) (h : nonnegative χ hc) : nonnegative ψ hψ :=
    ⟨⟨a,h.val⟩,h.property⟩
  let rep (i : Set.range c) := pairG (letter L i.property.choose) 1
  let T := pairG 1 '' S ∪ Set.range rep
  refine ⟨hψ,fp_one_of_cayley _ R T ((hS.image _).union (Set.finite_range _)) ?_⟩
  intro P pone step
  have right (a : RAAG L) (h : nonnegative χ hc) :
      P (pairG a 1) ↔ P (pairG a h) := by
    refine hconn (fun t => P (pairG a 1) ↔ P (pairG a t)) Iff.rfl ?_ h
    intro t s hs'
    have he : pairG a t * pairG 1 s = pairG a (t*s) := by
      apply Subtype.ext
      apply SemidirectProduct.ext
      · change a * artinAction L t.val 1 = a
        rw [map_one,mul_one]
      · rfl
    rw [← he]
    exact iff_congr Iff.rfl (step _ _ (Set.mem_union_left _ ⟨s,hs',rfl⟩))
  have left (a : RAAG L) : P (pairG a 1) := by
    apply vertex_connected L (fun b => P (pairG b 1)) pone _ a
    intro b v
    let i : Set.range c := ⟨c v,v,rfl⟩
    obtain ⟨t,ht⟩ := hc' i.property.choose v i.property.choose_spec
    have he : pairG b t * rep i = pairG (b * letter L v) t := by
      apply Subtype.ext
      apply SemidirectProduct.ext
      · change b * permute L t.val (letter L i.property.choose) = b * letter L v
        rw [perm_letter,ht]
      · exact mul_one t.val
    have he' := step (pairG b t) (rep i) (Set.mem_union_right _ ⟨i,rfl⟩)
    rw [he] at he'
    exact (right b t).trans (he'.trans (right _ t).symm)
  intro g
  exact (right g.val.left ⟨g.val.right,g.property⟩).mp (left g.val.left)

/-- A finite resolution through degree one forces connectivity of some
right Cayley graph with finitely many labels (ignoring edge directions), even for monoids. -/
theorem cayley_of_fp_one (J : Type) [Monoid J] (R : Type) [CommRing R] [Nontrivial R]
    (h : TypeFP J R 1) : ∃ S : Set J, S.Finite ∧
      ∀ P : J → Prop, P 1 → (∀ g s, s ∈ S → (P g ↔ P (g*s))) → ∀ g, P g := by
  classical
  obtain ⟨p, ⟨q⟩⟩ := h
  obtain ⟨w,hw⟩ := p.onto 1
  let z : Fin q.rank → Free J R p.rank :=
    fun i => (q.proj (Finsupp.single (1,i) 1)).val
  let S : Finset J := (w.support ∪ Finset.univ.biUnion fun i => (z i).support).image Prod.fst
  refine ⟨S, S.finite_toSet, ?_⟩
  intro P h1 hstep x
  -- Test the first differential against the indicator of an invariant set.
  let c : J → R := fun g => if P g then 1 else 0
  let f : Free J R p.rank →ₗ[R] R :=
    Finsupp.lsum R (fun i : J × Fin p.rank =>
      c i.1 • (p.proj.comp (Finsupp.lsingle i)))
  have ha {n : ℕ} (g : J) (i : J × Fin n) (a : R) :
      act g (Finsupp.single i a) = Finsupp.single (g * i.1, i.2) a := by
    rw [act, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hf (g : J) (u : Free J R p.rank) (hu : ∀ i ∈ u.support, i.1 ∈ S) :
      f (act g u) = c g * p.proj u := by
    rw [← Finsupp.sum_single u]
    simp only [Finsupp.sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have he : c (g*i.1) = c g := by simp only [c, ← hstep g i.1 (hu i hi)]
    have hp := p.equiv g (Finsupp.single i (u i))
    rw [ha, LinearMap.id_apply] at hp
    simp only [ha, f, Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.comp_apply,
      Finsupp.lsingle_apply, smul_eq_mul, he, hp]
  have hzero (u : Free J R q.rank) : f (q.proj u).val = 0 := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, Submodule.coe_add, hu, hv, zero_add]
    | single i a =>
      obtain ⟨g,j⟩ := i
      have hu : Finsupp.single (g,j) a =
          a • act g (Finsupp.single (1,j) (1 : R)) := by
        rw [ha, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hu, map_smul, q.equiv, Submodule.coe_smul_of_tower, map_smul]
      change a • f (act g (z j)) = 0
      have hz : p.proj (z j) = 0 :=
        LinearMap.mem_ker.mp (q.proj (Finsupp.single (1,j) 1)).property
      rw [hf g (z j) (fun i hi => Finset.mem_image_of_mem Prod.fst
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hi⟩))),
        hz, mul_zero, smul_zero]
  have he : act x w - act (1 : J) w ∈ p.proj.ker := by
    rw [LinearMap.mem_ker, map_sub, p.equiv, p.equiv, sub_self]
  obtain ⟨u,hu⟩ := q.onto ⟨_,he⟩
  have hh := hzero u
  rw [hu] at hh
  change f (act x w - act (1 : J) w) = 0 at hh
  have hwS : ∀ i ∈ w.support, i.1 ∈ S :=
    fun i hi => Finset.mem_image_of_mem Prod.fst (Finset.mem_union_left _ hi)
  rw [map_sub, hf x w hwS, hf 1 w hwS, hw, mul_one, mul_one, sub_eq_zero] at hh
  by_contra hx
  simp [c, hx, h1] at hh

/-- Over a nonzero ring, type FP₁ implies finite generation. -/
theorem fg_of_fp_one (J : Type) [Group J] (R : Type) [CommRing R] [Nontrivial R]
    (h : TypeFP J R 1) : Group.FG J := by
  obtain ⟨S,hs,hc⟩ := cayley_of_fp_one J R h
  refine Group.fg_iff.mpr ⟨S, (Subgroup.closure S).eq_top_iff'.mpr ?_, hs⟩
  apply hc (fun j => j ∈ Subgroup.closure S) (Subgroup.one_mem _)
  intro g s h
  exact ((Subgroup.closure S).mul_mem_cancel_right (Subgroup.subset_closure h)).symm

section DiscreteBNS
variable {J : Type} [Group J] (χ : J →* Multiplicative ℤ)
    (t : J) (ht : (χ t).toAdd = 1)

private theorem bns_horiz (ht : (χ t).toAdd = 1) (x : J) :
    x * (t ^ (χ x).toAdd)⁻¹ ∈ χ.ker := by
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  rw [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, ht, toAdd_one]
  simp

private theorem bns_ker_positive (ht : (χ t).toAdd = 1)
    (R : Type) [CommRing R] [h : Group.FG χ.ker] : TypeFP (positive χ) R 1 := by
  let f : χ.ker → positive χ := fun x => ⟨x.val, by
    change 0 ≤ (χ x.val).toAdd
    rw [MonoidHom.mem_ker.mp x.property,toAdd_one]⟩
  let u : positive χ := ⟨t,show 0 ≤ (χ t).toAdd by rw [ht]; decide⟩
  obtain ⟨S,hs,hc⟩ := cayley_of_fp_one χ.ker ℤ (fp_one_of_fg χ.ker ℤ)
  apply fp_one_of_cayley _ R (insert u (f '' S)) ((hs.image f).insert _)
  intro P h1 hstep x
  have hker : ∀ y, P (f y) := by
    apply hc (fun y => P (f y)) h1
    intro g s h
    exact hstep (f g) (f s) (Set.mem_insert_of_mem _ (Set.mem_image_of_mem f h))
  have hpow (y : χ.ker) (i : ℕ) : P (f y * u ^ i) := by
    induction i with
    | zero => simpa using hker y
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hstep _ u (Set.mem_insert _ _)).mp ih
  let y : χ.ker := ⟨_,bns_horiz χ t ht x.val⟩
  have hx : 0 ≤ (χ x.val).toAdd := x.property
  have he : f y * u ^ (χ x.val).toAdd.toNat = x := by
    apply Subtype.ext
    change x.val * (t ^ (χ x.val).toAdd)⁻¹ * t ^ (χ x.val).toAdd.toNat = x.val
    rw [← zpow_natCast, Int.toNat_of_nonneg hx, inv_mul_cancel_right]
  exact he ▸ hpow y _

/-- A finite set in the kernel whose nonnegative conjugates generate it. -/
private theorem bns_shift (ht : (χ t).toAdd = 1) (R : Type) [CommRing R] [Nontrivial R]
    (h : TypeFP (positive χ) R 1) :
    ∃ S : Set J, S.Finite ∧ S ⊆ χ.ker ∧ ∀ L : Subgroup J,
      (∀ y ∈ S, ∀ i : ℕ, MulAut.conj (t ^ i) y ∈ L) → χ.ker ≤ L := by
  obtain ⟨S,hs,hc⟩ := cayley_of_fp_one _ R h
  let f : J → J := fun x => x * (t ^ (χ x).toAdd)⁻¹
  refine ⟨(fun x : positive χ => f x.val) '' S, hs.image _, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact bns_horiz χ t ht _
  intro L hL
  have hpos : ∀ g : positive χ, f g.val ∈ L := by
    apply hc (fun g => f g.val ∈ L)
    · change f 1 ∈ L
      simp [f]
    intro x y hy
    have hx : 0 ≤ (χ x.val).toAdd := x.property
    have hxy := hL (f y.val) ⟨y,hy,rfl⟩ (χ x.val).toAdd.toNat
    rw [← zpow_natCast, Int.toNat_of_nonneg hx] at hxy
    have he : f (x*y).val = f x.val * MulAut.conj (t ^ (χ x.val).toAdd) (f y.val) := by
      change f (x.val*y.val) = _
      simp only [f, map_mul, toAdd_mul, zpow_add, mul_inv_rev, MulAut.conj_apply,
        mul_assoc, inv_mul_cancel_left]
    rw [he]
    exact (L.mul_mem_cancel_right hxy).symm
  intro x hx
  have he := MonoidHom.mem_ker.mp hx
  have hpos' : x ∈ positive χ := by
    change 0 ≤ (χ x).toAdd
    rw [he,toAdd_one]
  have hh : f x ∈ L := hpos ⟨x,hpos'⟩
  simpa [f,he] using hh

private theorem bns_bound (L : ℕ → Subgroup J) (hL : Monotone L) (A : Set J)
    (hA : A.Finite) (h : A ⊆ (↑(⨆ n, L n) : Set J)) : ∃ n, A ⊆ (L n : Set J) := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert x A _ _ ih =>
    obtain ⟨i,hi⟩ := (Subgroup.mem_iSup_of_directed hL.directed_le).mp (h (Set.mem_insert x A))
    obtain ⟨j,hj⟩ := ih (fun _ h' => h (Set.mem_insert_of_mem _ h'))
    refine ⟨max i j, ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · exact hL (le_max_left i j) hi
    · exact hL (le_max_right i j) (hj hy)

/-- A surjective discrete character has finitely generated kernel precisely when
both nonnegative half-monoids have type FP₁ over a nonzero commutative ring. -/
theorem fg_ker_iff_fp_one (hχ : Surjective χ) (R : Type) [CommRing R] [Nontrivial R] :
    Group.FG χ.ker ↔ TypeFP (positive χ) R 1 ∧ TypeFP (positive χ⁻¹) R 1 := by
  obtain ⟨t,ht⟩ := hχ (Multiplicative.ofAdd 1)
  have hpos : (χ t).toAdd = 1 := by rw [ht]; rfl
  have hneg : (χ⁻¹ t⁻¹).toAdd = 1 := by
    rw [MonoidHom.inv_apply, map_inv χ, inv_inv,hpos]
  have hk : (χ⁻¹).ker = χ.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
  constructor
  · intro h
    have h' : Group.FG (χ⁻¹).ker := hk.symm ▸ h
    exact ⟨bns_ker_positive χ t hpos R,bns_ker_positive χ⁻¹ t⁻¹ hneg R⟩
  rintro ⟨hp,hm⟩
  obtain ⟨A,hA,hAk,hAp⟩ := bns_shift χ t hpos R hp
  obtain ⟨B,hB,hBk,hBm⟩ := bns_shift χ⁻¹ t⁻¹ hneg R hm
  rw [hk] at hBk hBm
  -- Increase a finite band of negative shifts until it contains A and t B t⁻¹.
  let W (n : ℕ) : Set J := ⋃ i ∈ Set.Iic n, (MulAut.conj (t⁻¹ ^ i)) '' B
  let L (n : ℕ) := Subgroup.closure (W n)
  have hmono : Monotone L := by
    intro n m hnm
    apply Subgroup.closure_mono
    intro x hx
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i, Set.mem_Iic.mpr ((Set.mem_Iic.mp hi).trans hnm),he⟩
  have hK : χ.ker ≤ ⨆ n, L n := by
    apply hBm
    intro y hy i
    apply (Subgroup.mem_iSup_of_directed hmono.directed_le).mpr
    exact ⟨i, Subgroup.subset_closure
      (Set.mem_iUnion₂.mpr ⟨i,Set.mem_Iic.mpr le_rfl,Set.mem_image_of_mem _ hy⟩)⟩
  obtain ⟨n,hn⟩ := bns_bound L hmono (A ∪ MulAut.conj t '' B) (hA.union (hB.image _)) (by
    rintro x (hx | ⟨y,hy,rfl⟩)
    · exact hK (hAk hx)
    · apply hK
      rw [MulAut.conj_apply]
      exact Subgroup.Normal.conj_mem y (hBk hy) _)
  -- Conjugating this band by t sends each generator back into its closure.
  have hs : L n ≤ (L n).comap (MulAut.conj t).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨i,hi,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
    change MulAut.conj t (MulAut.conj (t⁻¹ ^ i) y) ∈ L n
    cases i with
    | zero =>
      rw [pow_zero, map_one, MulAut.one_apply]
      exact hn (Or.inr (Set.mem_image_of_mem _ hy))
    | succ i =>
      rw [← MulAut.mul_apply, ← map_mul, pow_succ', mul_inv_cancel_left]
      exact Subgroup.subset_closure (Set.mem_iUnion₂.mpr
        ⟨i, Set.mem_Iic.mpr (Nat.le_of_succ_le (Set.mem_Iic.mp hi)), Set.mem_image_of_mem _ hy⟩)
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
  refine ⟨W n, le_antisymm ?_ ?_, (Set.finite_Iic n).biUnion fun i _ => hB.image _⟩
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨i,_,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
    change MulAut.conj _ _ ∈ χ.ker
    rw [MulAut.conj_apply]
    exact Subgroup.Normal.conj_mem y (hBk hy) _
  · apply hAp
    intro y hy i
    induction i with
    | zero =>
      rw [pow_zero, map_one, MulAut.one_apply]
      exact hn (Or.inl hy)
    | succ i ih =>
      rw [pow_succ', map_mul, MulAut.mul_apply]
      exact hs ih

end DiscreteBNS

/-- The homological analogue of the discrete criterion in degree one. -/
theorem discrete_hom_sigma_one {J : Type} [Group J] (χ : J →* Multiplicative ℤ)
    (hχ : Surjective χ) (R : Type) [CommRing R] [Nontrivial R] :
    TypeFP χ.ker R 1 ↔ HomSigma J R (fun g => ((χ g).toAdd : ℝ)) 1 ∧
      HomSigma J R (fun g => -((χ g).toAdd : ℝ)) 1 := by
  have hs (ψ : J →* Multiplicative ℤ) (hψ : Surjective ψ) :
      HomSigma J R (fun g => ((ψ g).toAdd : ℝ)) 1 ↔ TypeFP (positive ψ) R 1 := by
    have hc : RealCharacter J (fun g => ((ψ g).toAdd : ℝ)) := by
      refine ⟨fun g k => by simp only [map_mul,toAdd_mul,Int.cast_add],?_⟩
      obtain ⟨g,hg⟩ := hψ (Multiplicative.ofAdd 1)
      exact ⟨g, by simp [hg]⟩
    have e : nonnegative _ hc = positive ψ := by
      ext g
      change 0 ≤ ((ψ g).toAdd : ℝ) ↔ 0 ≤ (ψ g).toAdd
      exact_mod_cast Iff.rfl
    rw [← e]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hc,h⟩⟩
  have hi : Surjective (χ⁻¹ : J →* Multiplicative ℤ) := by
    intro x
    obtain ⟨g,hg⟩ := hχ x⁻¹
    exact ⟨g,by rw [MonoidHom.inv_apply,hg,inv_inv]⟩
  have he : (fun g => -((χ g).toAdd : ℝ)) = (fun g => ((χ⁻¹ g).toAdd : ℝ)) := by
    funext g
    rw [MonoidHom.inv_apply,toAdd_inv,Int.cast_neg]
  rw [he, hs χ hχ, hs χ⁻¹ hi, ← fg_ker_iff_fp_one χ hχ R]
  exact ⟨fg_of_fp_one _ R,fun h => @fp_one_of_fg χ.ker _ h R _⟩

/-- Exact homological degree-one formula on the entire translation
subspace. Neither a classifying-space theorem nor a Sigma comparison
theorem is needed. -/
theorem sigma_one_formula [Infinite X] [Group.FG U] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
    (w : Fin d → ℝ) (hw : w ≠ 0) :
    HomSigma (Ambient A d) R (realLift A w) 1 ↔
      ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v := by
  refine ⟨hom_sigma_necessary A R w 1,fun h => ?_⟩
  have hm := (stabilizer_rays A hd w hw 1).mpr h
  let := wreath_fg A hp
  have ho : OrbitTest (arrows A d) ⊤ 1 := by
    have he : (⊤ : Subgroup (Actors A d)) = over A ⊤ := by ext; exact iff_of_true trivial trivial
    rw [he,action_test A hd]
    exact all_translations hp d 1
  apply sigma_one_graph (arrows A d) _ (real_coord_character A w hw) ho _ _ R
  · intro a
    let c : Cliques (arrows A d) 1 :=
      ⟨fun _ => a,fun i j hne => False.elim (hne (Subsingleton.elim i j))⟩
    obtain ⟨g,hg,hχ⟩ := hm 1 le_rfl c
    exact ⟨g,hg.2 0,hχ⟩
  · obtain ⟨g,hg⟩ := (real_coord_character A w hw).2
    have cent (u : Vec d) (b : Actors A d) :
        Commute ((1,Multiplicative.ofAdd u) : Actors A d) b := by
      show (_,_) * b = b * (_, _)
      ext <;> simp [mul_comm]
    rcases lt_or_gt_of_ne hg with hn|hn
    · exact ⟨(1,Multiplicative.ofAdd (-Z g)), by
        change 0 < evalR w (-Z g)
        simpa [evalR,sum_neg_distrib] using neg_pos.mpr hn, cent _⟩
    · exact ⟨(1,Multiplicative.ofAdd (Z g)),hn,cent _⟩

/-- Finite generation is sharp for every primitive kernel in the dyadic model. -/
theorem dyadic_kernel_fg (hd : 0 < d) {v : Vec d} (hv : Primitive v) :
    Group.FG (character DyadicAction.action v).ker ↔ 1 < weight v := by
  let : Infinite DyadicAction.Points := DyadicAction.infinite_points
  let := DyadicAction.fg
  refine ⟨fun h => ?_,kernel_fg _ hd DyadicAction.oligo hv⟩
  by_contra! hle
  exact kernel_not_fp DyadicAction.action ℤ v hv (typeFP_of_le hle (fp_one_of_fg _ ℤ))

/-- Unconditional degree-one membership and obstruction, for every R. -/
theorem dyadic_sigma_one (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
    (w : Fin d → ℝ) (hw : w ≠ 0) :
    HomSigma (Ambient DyadicAction.action d) R (realLift DyadicAction.action w) 1 ↔
      ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v := by
  let : Infinite DyadicAction.Points := DyadicAction.infinite_points
  let := DyadicAction.fg
  exact sigma_one_formula _ DyadicAction.oligo hd R w hw

/-- The kernel at slope one is finitely generated and fails FP₂
over every nonzero commutative ring. -/
theorem sharp_second_degree (R : Type) [CommRing R] [Nontrivial R] :
    Group.FG (character DyadicAction.action (slope 1)).ker ∧
    TypeFP (character DyadicAction.action (slope 1)).ker R 1 ∧
    ¬ TypeFP (character DyadicAction.action (slope 1)).ker R 2 ∧
    HomSigma (Ambient DyadicAction.action 2) R (sigmaPath DyadicAction.action 1) 1 ∧
    ¬ HomSigma (Ambient DyadicAction.action 2) R (sigmaPath DyadicAction.action 1) 2 := by
  let : Infinite DyadicAction.Points := DyadicAction.infinite_points
  have hv : Primitive (slope 1) := ⟨step (1,false),by simp [pair,step,slope]⟩
  have hw : weight (slope 1) = 2 := by simp [weight,slope]
  have fg := (dyadic_kernel_fg (by decide : 0 < 2) hv).mpr (by omega)
  refine ⟨fg,fp_one_of_fg _ R,(all_degrees_not_fp 1).2 R,?_,by simpa using dyadic_omission 1 R⟩
  let w := fun i : Fin 2 => if i = 0 then (1:ℝ) else 1
  have hw' : w ≠ 0 := fun e => by have := congrFun e 0; simp [w] at this
  apply (dyadic_sigma_one (by decide) R w hw').mpr
  apply (stabilizer_rays DyadicAction.action (by decide) w hw' 1).mp
  change (1:ℝ) ∈ Chart DyadicAction.action 1
  rw [chart_formula]
  intro a b hb ht he
  rw [eq_div_iff (Int.cast_ne_zero.mpr hb),one_mul] at he
  have e : b = a := by exact_mod_cast he
  have := Int.natAbs_pos.mpr hb
  omega

end Resolution

namespace Resolution

/-- Every monoid has the obvious one-generator augmentation cover. -/
theorem fp_zero (J : Type) [Monoid J] (R : Type) [CommRing R] : TypeFP J R 0 := by
  let ε : Free J R 1 →ₗ[R] R := Finsupp.lsum R (fun _ => LinearMap.id)
  have hε (i : J × Fin 1) (a : R) : ε (Finsupp.single i a) = a := by
    simp only [ε,Finsupp.lsum_single,LinearMap.id_apply]
  refine ⟨⟨1,ε,fun a => ⟨Finsupp.single (1,0) a,hε _ _⟩,?_⟩⟩
  intro g w
  have he : ε.comp (act g) = ε := by
    apply Finsupp.lhom_ext
    intro i a
    rw [LinearMap.comp_apply,act_single,hε,hε]
  exact DFunLike.congr_fun he w

/-- Both initial homological inclusions are strict on the same explicit group. -/
theorem first_two_drops (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : n ≤ 1) :
    {χ | HomSigma (Ambient DyadicAction.action 2) R χ (n+1)} ⊂
      {χ | HomSigma (Ambient DyadicAction.action 2) R χ n} := by
  refine ⟨?_,fun h => dyadic_omission n R (h (a:=sigmaPath DyadicAction.action n) ?_)⟩
  · rintro χ ⟨hc,hf⟩
    exact ⟨hc,typeFP_of_le (Nat.le_succ n) hf⟩
  · change HomSigma _ _ _ _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact ⟨sigmaPath_character _ _,fp_zero _ _⟩
    · simpa using (sharp_second_degree R).2.2.2.1

/-- Over every nonzero commutative ring the kernels at the first two slopes
have exact homological finiteness lengths zero and one. -/
theorem first_two_lengths (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : n ≤ 1) :
    TypeFP (character DyadicAction.action (slope n)).ker R n ∧
      ¬ TypeFP (character DyadicAction.action (slope n)).ker R (n+1) := by
  refine ⟨?_,(all_degrees_not_fp n).2 R⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact fp_zero _ _
  · exact (sharp_second_degree R).2.1

end Resolution

/-- The translation lattice is a split quotient. -/
theorem translation_split (A : OrderAction U X) (d : ℕ) :
    ∃ (π : Ambient A d →* Multiplicative (Vec d)) (s : Multiplicative (Vec d) →* Ambient A d),
      (∀ x, π (s x) = x) ∧ (∀ g, (π g).toAdd = Z g.right) := by
  let π := (MonoidHom.snd (Wreath A) (Multiplicative (Vec d))).comp
    (SemidirectProduct.rightHom : Ambient A d →* Actors A d)
  let s : Multiplicative (Vec d) →* Ambient A d :=
    SemidirectProduct.inr.comp (MonoidHom.inr (Wreath A) (Multiplicative (Vec d)))
  exact ⟨π,s,fun _ => rfl,fun _ => rfl⟩

/-- The sum of exponents of all letters is unchanged by every actor. -/
private theorem letter_total (L : GraphAction H V) :
    ∃ χ : ProductGroup L →* Multiplicative ℤ, ∀ v, (χ ⟨letter L v,1⟩).toAdd = 1 := by
  let p : RAAG L →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f:=fun _ => Multiplicative.ofAdd (1:ℤ)) (by
      rintro _ ⟨a,b,_,rfl⟩
      simp [FreeGroup.lift_apply_of])
  have h (v) : p (letter L v) = Multiplicative.ofAdd (1:ℤ) :=
    PresentedGroup.toGroup.of _
  let χ : ProductGroup L →* Multiplicative ℤ :=
    SemidirectProduct.lift p 1 (by
      intro g
      apply PresentedGroup.ext
      intro v
      change p (permute L g (letter L v)) = MulAut.conj (1 : Multiplicative ℤ) (p (letter L v))
      rw [perm_letter,h,h, MulAut.conj_apply,one_mul,inv_one,mul_one]
      )
  refine ⟨χ,fun v => ?_⟩
  change (p (letter L v) * 1).toAdd = 1
  rw [mul_one,h]
  rfl

/-- A limitation of the linear-order model. The sum of the Artin
exponents detects a character outside the translation subspace. -/
theorem extra_character [Nonempty X] (A : OrderAction U X) (hd : 0 < d) :
    ∃ χ : Ambient A d → ℝ, RealCharacter _ χ ∧ ∀ w : Fin d → ℝ, χ ≠ realLift A w := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let j : Fin d := ⟨0,hd⟩
  let a : Arrow X d := ⟨j,x,x,(j,false),0,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨χ,hχ⟩ := letter_total (arrows A d)
  let g : Ambient A d := ⟨letter (arrows A d) a,1⟩
  have hg : (χ g).toAdd = 1 := hχ a
  refine ⟨fun z => ((χ z).toAdd : ℝ),⟨fun u v => by simp [toAdd_mul],g,?_⟩,?_⟩
  · simp [hg]
  · intro w h
    have e := congrFun h g
    change ((χ g).toAdd : ℝ) = evalR w 0 at e
    simp [hg,evalR] at e

section
variable {n m d : ℕ} {X U H V : Type} [LinearOrder X] [Group U] [Group H]

namespace Circle
open DyadicAction

/-- The holonomy group and its two distinguished elements. -/
abbrev HQ := Multiplicative (ZMod 2 × ZMod 2)
def hA : HQ := Multiplicative.ofAdd (1,0)
def hB : HQ := Multiplicative.ofAdd (0,1)

/-- Scaled integral translation coordinates in the Hantzsche–Wendt group.
The diagonal signs are determined by the parities of the first two coordinates. -/
structure Q where
  x : ℤ
  y : ℤ
  z : ℤ
  parity : y % 2 = z % 2

private theorem hw_ext {a b : Q} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) :
    a = b := by
  cases a
  cases b
  congr

def twist (i x : ℤ) : ℤ := if i % 2 = 0 then x else -x

private theorem twist_parity (i x : ℤ) : (twist i x) % 2 = x % 2 := by
  unfold twist
  split <;> omega

private theorem twist_add (i x y : ℤ) : twist i (x + y) = twist i x + twist i y := by
  unfold twist
  split <;> omega

private theorem twist_comp (i j k x : ℤ) (h : k % 2 = (i+j) % 2) :
    twist k x = twist i (twist j x) := by
  unfold twist
  split_ifs <;> omega

private theorem twist_step (x y z : ℤ) : (x + twist y z) % 2 = (x + z) % 2 := by
  unfold twist
  split <;> omega

instance : One Q := ⟨⟨0,0,0,rfl⟩⟩

instance : Mul Q := ⟨fun a b =>
  ⟨a.x + twist a.y b.x, a.y + twist a.x b.y, a.z + twist (a.x+a.y) b.z, by
    rw [twist_step,twist_step]
    have := a.parity
    have := b.parity
    omega⟩⟩

instance : Inv Q := ⟨fun a =>
  ⟨-twist a.y a.x, -twist a.x a.y, -twist (a.x+a.y) a.z, by
    have := a.parity
    have := twist_parity a.x a.y
    have := twist_parity (a.x+a.y) a.z
    omega⟩⟩

private theorem hw_x (a b : Q) : (a*b).x = a.x + twist a.y b.x := rfl
private theorem hw_y (a b : Q) : (a*b).y = a.y + twist a.x b.y := rfl
private theorem hw_z (a b : Q) : (a*b).z = a.z + twist (a.x+a.y) b.z := rfl

instance : Group Q where
  mul_assoc a b c := by
    have hx : (a*b).x % 2 = (a.x+b.x) % 2 := twist_step _ _ _
    have hy : (a*b).y % 2 = (a.y+b.y) % 2 := twist_step _ _ _
    have hz : ((a*b).x+(a*b).y) % 2 = (a.x+a.y+(b.x+b.y)) % 2 := by omega
    apply hw_ext
    · rw [hw_x, twist_comp _ _ _ _ hy,hw_x,hw_x,hw_x,twist_add,add_assoc]
    · rw [hw_y, twist_comp _ _ _ _ hx,hw_y,hw_y,hw_y,twist_add,add_assoc]
    · rw [hw_z, twist_comp _ _ _ _ hz,hw_z,hw_z,hw_z,twist_add,add_assoc]
  one_mul a := by
    apply hw_ext <;> simp [hw_x,hw_y,hw_z,show (1 : Q).x = 0 from rfl,
      show (1 : Q).y = 0 from rfl,show (1 : Q).z = 0 from rfl,twist]
  mul_one a := by
    apply hw_ext <;> simp [hw_x,hw_y,hw_z,show (1 : Q).x = 0 from rfl,
      show (1 : Q).y = 0 from rfl,show (1 : Q).z = 0 from rfl,twist]
  inv_mul_cancel a := by
    have hx : (a⁻¹).x % 2 = a.x % 2 := by
      change (-twist _ _) % 2 = _
      have := twist_parity a.y a.x
      omega
    have hy : (a⁻¹).y % 2 = a.y % 2 := by
      change (-twist _ _) % 2 = _
      have := twist_parity a.x a.y
      omega
    apply hw_ext
    · rw [hw_x]
      change -twist a.y a.x + twist _ _ = 0
      simp [twist,hy]
    · rw [hw_y]
      change -twist a.x a.y + twist _ _ = 0
      simp [twist,hx]
    · rw [hw_z]
      change -twist (a.x+a.y) a.z + twist _ _ = 0
      have h : ((a⁻¹).x+(a⁻¹).y)%2 = (a.x+a.y)%2 := by omega
      simp [twist,h]

private theorem hw_cast (x y : ℤ) :
    ((x : ZMod 2) = (y : ZMod 2)) ↔ x % 2 = y % 2 := by
  rw [← (ZMod.val_injective 2).eq_iff, ← Int.ofNat_inj, ZMod.val_intCast, ZMod.val_intCast]
  rfl

/-- The two parity coordinates of a scaled affine motion. -/
def hol : Q →* HQ where
  toFun g := Multiplicative.ofAdd ((g.x : ZMod 2), (g.y : ZMod 2))
  map_one' := by
    change Multiplicative.ofAdd (((0 : ℤ) : ZMod 2), ((0 : ℤ) : ZMod 2)) = (1 : HQ)
    rw [Int.cast_zero]
    rfl
  map_mul' g k := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul]
    apply Prod.ext
    · change (((g*k).x : ZMod 2)) = (g.x : ZMod 2) + (k.x : ZMod 2)
      rw [← Int.cast_add, hw_cast, hw_x, twist_step]
    · change (((g*k).y : ZMod 2)) = (g.y : ZMod 2) + (k.y : ZMod 2)
      rw [← Int.cast_add, hw_cast, hw_y, twist_step]

theorem hol_onto : Surjective hol := by
  intro a
  refine ⟨⟨a.toAdd.1.val,a.toAdd.2.val,a.toAdd.2.val,rfl⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  change (((a.toAdd.1.val : ℤ) : ZMod 2), ((a.toAdd.2.val : ℤ) : ZMod 2)) = a.toAdd
  rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem hol_index : hol.ker.index = 4 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hol_onto,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]

private theorem hw_ker (u : Q) : u ∈ hol.ker ↔ u.x % 2 = 0 ∧ u.y % 2 = 0 := by
  rw [MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff]
  change ((u.x : ZMod 2),(u.y : ZMod 2)) = (0,0) ↔ _
  rw [Prod.mk.injEq, ← Int.cast_zero (R := ZMod 2), hw_cast, hw_cast]
  rfl

private theorem hw_square (g : Q) : g^2 ∈ hol.ker := by
  rw [hw_ker, pow_two, hw_x, hw_y, twist_step, twist_step]
  omega

private theorem hw_lmul (g u : Q) (hu : u ∈ hol.ker) :
    (u*g).x = u.x + g.x ∧ (u*g).y = u.y + g.y ∧ (u*g).z = u.z + g.z := by
  obtain ⟨hx,hy⟩ := (hw_ker u).mp hu
  have hz : (u.x+u.y)%2 = 0 := by omega
  simp [hw_x, hw_y, hw_z, twist, hx, hy, hz]

private theorem hw_pow (u : Q) (hu : u ∈ hol.ker) (n : ℕ) :
    (u^n).x = n * u.x ∧ (u^n).y = n * u.y ∧ (u^n).z = n * u.z := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero, zero_mul]
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hx,hy,hz⟩ := hw_lmul (u^n) u hu
    rw [pow_succ',hx,hy,hz,ih.1,ih.2.1,ih.2.2,Nat.cast_succ]
    simp [add_mul,add_comm]

theorem Q_torsion (g : Q) (m : ℕ) (hm : 0 < m) (h : g^m = 1) : g = 1 := by
  have hh := hw_pow _ (hw_square g) m
  rw [← pow_mul, Nat.mul_comm, pow_mul,h, one_pow] at hh
  have h2 : (g^2).x = 0 ∧ (g^2).y = 0 ∧ (g^2).z = 0 := by
    have hne : (m : ℤ) ≠ 0 := by omega
    change 0 = _ ∧ 0 = _ ∧ 0 = _ at hh
    exact ⟨(mul_eq_zero.mp hh.1.symm).resolve_left hne,
      (mul_eq_zero.mp hh.2.1.symm).resolve_left hne, (mul_eq_zero.mp hh.2.2.symm).resolve_left hne⟩
  have hp := g.parity
  rw [pow_two, hw_x, hw_y, hw_z] at h2
  unfold twist at h2
  split_ifs at h2 <;> apply hw_ext <;> change _ = (0 : ℤ) <;> omega

/-- The two screw motions in scaled coordinates. -/
def screwA : Q := ⟨1,0,0,rfl⟩
def screwB : Q := ⟨0,1,1,rfl⟩

theorem hol_screwA : hol screwA = hA := by
  apply Multiplicative.toAdd.injective
  change (((1 : ℤ) : ZMod 2), ((0 : ℤ) : ZMod 2)) = (1,0)
  simp

theorem hol_screwB : hol screwB = hB := by
  apply Multiplicative.toAdd.injective
  change (((0 : ℤ) : ZMod 2), ((1 : ℤ) : ZMod 2)) = (0,1)
  simp

/-- Inserting the same pure translation four times along the successive
holonomy classes makes its four signed contributions cancel. -/
private theorem hw_cancel (u : Q) (hu : u ∈ hol.ker) :
    (u * screwA * u * screwB)^2 = (screwA * screwB)^2 := by
  let a : Q := ⟨2*u.x+1,0,0,rfl⟩
  have ha : u * screwA * u = a := by
    obtain ⟨hx,hy,hz⟩ := hw_lmul screwA u hu
    obtain ⟨he,hf⟩ := (hw_ker u).mp hu
    have hi : (u.x + 1) % 2 = 1 := by omega
    have hj : (u.x + 1 + u.y) % 2 = 1 := by omega
    apply hw_ext
    · rw [hw_x,hx,hy]
      change u.x + 1 + twist (u.y+0) u.x = 2*u.x+1
      simp only [twist,add_zero,hf,ite_true]
      omega
    · rw [hw_y,hx,hy]
      change u.y + 0 + twist (u.x+1) u.y = 0
      simp [twist,hi]
    · rw [hw_z,hx,hy,hz]
      change u.z + 0 + twist (u.x+1+(u.y+0)) u.z = 0
      simp [twist,hj]
  rw [ha]
  have hi : (2*u.x+1)%2 = 1 := by omega
  apply hw_ext <;> simp [pow_two,hw_x,hw_y,hw_z,screwA,screwB,a,twist,hi]

theorem Q_vanish (χ : Q → ℝ) (h : ∀ x y, χ (x*y) = χ x + χ y) (x : Q) : χ x = 0 := by
  have e := congrArg χ (hw_cancel _ (hw_square x))
  simp only [pow_two,h] at e
  linarith

/-- Pure translations are an index-four lattice of rank three. -/
theorem hol_ker_equiv : Nonempty (hol.ker ≃* Multiplicative (Fin 3 → ℤ)) := by
  let F : Multiplicative (Fin 3 → ℤ) → hol.ker := fun v =>
    ⟨⟨2 * v.toAdd 0, 2 * v.toAdd 1, 2 * v.toAdd 2, by omega⟩,
      (hw_ker _).mpr (by change (2 * v.toAdd 0)%2 = 0 ∧ (2 * v.toAdd 1)%2 = 0; omega)⟩
  let f : Multiplicative (Fin 3 → ℤ) →* hol.ker :=
    { toFun := F
      map_one' := by
        apply Subtype.ext
        apply hw_ext <;> change (2 : ℤ) * 0 = 0 <;> rfl
      map_mul' := by
        intro u v
        obtain ⟨hx,hy,hz⟩ := hw_lmul (F v).val (F u).val (F u).property
        apply Subtype.ext
        change (F (u*v)).val = (F u).val * (F v).val
        apply hw_ext
        · rw [hx]
          exact mul_add 2 (u.toAdd 0) (v.toAdd 0)
        · rw [hy]
          exact mul_add 2 (u.toAdd 1) (v.toAdd 1)
        · rw [hz]
          exact mul_add 2 (u.toAdd 2) (v.toAdd 2) }
  have hf : Bijective f := by
    constructor
    · intro u v h
      have hx : 2 * u.toAdd 0 = 2 * v.toAdd 0 := congrArg Q.x (congrArg Subtype.val h)
      have hy : 2 * u.toAdd 1 = 2 * v.toAdd 1 := congrArg Q.y (congrArg Subtype.val h)
      have hz : 2 * u.toAdd 2 = 2 * v.toAdd 2 := congrArg Q.z (congrArg Subtype.val h)
      apply Multiplicative.toAdd.injective
      funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl|rfl|rfl <;> omega
    · intro u
      obtain ⟨hx,hy⟩ := (hw_ker _).mp u.property
      have hz := u.val.parity
      refine ⟨Multiplicative.ofAdd ![u.val.x / 2,u.val.y / 2,u.val.z / 2], ?_⟩
      apply Subtype.ext
      apply hw_ext
      · change 2 * (u.val.x / 2) = u.val.x
        omega
      · change 2 * (u.val.y / 2) = u.val.y
        omega
      · change 2 * (u.val.z / 2) = u.val.z
        omega
  exact ⟨(MulEquiv.ofBijective f hf).symm⟩

private theorem hw_zpow (u : Q) (hu : u ∈ hol.ker) (n : ℤ) :
    (u^n).x = n * u.x ∧ (u^n).y = n * u.y ∧ (u^n).z = n * u.z := by
  induction n using Int.induction_on with
  | zero =>
    simp only [zpow_zero, zero_mul]
    exact ⟨rfl,rfl,rfl⟩
  | succ n _ =>
    rw [← Int.natCast_succ,zpow_natCast]
    exact hw_pow u hu (n+1)
  | pred n _ =>
    have e := hw_pow u hu (n+1)
    obtain ⟨hx,hy,hz⟩ := hw_lmul (u ^ (- (n : ℤ) - 1)) (u ^ (n+1)) (hol.ker.pow_mem hu _)
    have h : u ^ (n+1) * u ^ (- (n : ℤ) - 1) = 1 := by
      rw [← zpow_natCast u (n+1),← zpow_add,show ((n+1 : ℕ) : ℤ)+(- (n : ℤ) - 1) = 0 by omega,
        zpow_zero]
    rw [h,e.1] at hx
    rw [h,e.2.1] at hy
    rw [h,e.2.2] at hz
    change (0 : ℤ) = _ at hx hy hz
    push_cast at hx hy hz
    exact ⟨by linarith,by linarith,by linarith⟩

theorem Q_generators : Subgroup.closure ({screwA,screwB} : Set Q) = ⊤ := by
  let L := Subgroup.closure ({screwA,screwB} : Set Q)
  have ha : screwA ∈ L := Subgroup.subset_closure (by simp)
  have hb : screwB ∈ L := Subgroup.subset_closure (by simp)
  have heven (g : Q) (hx : g.x%2 = 0) (hy : g.y%2 = 0) : g ∈ L := by
    let a := screwA ^ 2
    let b := screwB ^ 2
    let c := (screwB * screwA)^2
    have haq : a ∈ hol.ker := hw_square _
    have hbq : b ∈ hol.ker := hw_square _
    have hcq : c ∈ hol.ker := hw_square _
    have aux : a ^ (g.x/2) * b ^ (g.y/2) * c ^ (g.z/2) = g := by
      have ei := hw_lmul (b ^ (g.y/2)) _ (hol.ker.zpow_mem haq (g.x/2))
      have ej := hw_lmul (c ^ (g.z/2)) _ (hol.ker.mul_mem (hol.ker.zpow_mem haq (g.x/2))
        (hol.ker.zpow_mem hbq (g.y/2)))
      have ax := hw_zpow _ haq (g.x/2)
      have ay := hw_zpow _ hbq (g.y/2)
      have az := hw_zpow _ hcq (g.z/2)
      have hz := g.parity
      apply hw_ext
      · rw [ej.1,ei.1,ax.1,ay.1,az.1]
        change g.x/2 * 2 + g.y/2 * 0 + g.z/2 * 0 = g.x
        omega
      · rw [ej.2.1,ei.2.1,ax.2.1,ay.2.1,az.2.1]
        change g.x/2 * 0 + g.y/2 * 2 + g.z/2 * 0 = g.y
        omega
      · rw [ej.2.2,ei.2.2,ax.2.2,ay.2.2,az.2.2]
        change g.x/2 * 0 + g.y/2 * 0 + g.z/2 * 2 = g.z
        omega
    rw [← aux]
    exact L.mul_mem (L.mul_mem (L.zpow_mem (L.pow_mem ha _) _) (L.zpow_mem (L.pow_mem hb _) _))
      (L.zpow_mem (L.pow_mem (L.mul_mem hb ha) _) _)
  have hfirst (g : Q) (hx : g.x%2 = 0) : g ∈ L := by
    by_cases hy : g.y%2 = 0
    · exact heven _ hx hy
    apply (L.mul_mem_cancel_right hb).mp
    apply heven
    · rw [hw_x,twist_step]
      change (g.x + 0)%2 = 0
      rwa [add_zero]
    · rw [hw_y,twist_step]
      change (g.y + 1)%2 = 0
      omega
  apply (Subgroup.eq_top_iff' L).mpr
  intro g
  by_cases hx : g.x%2 = 0
  · exact hfirst g hx
  apply (L.mul_mem_cancel_right ha).mp
  apply hfirst
  rw [hw_x,twist_step]
  change (g.x + 1)%2 = 0
  omega

theorem Q_fg : Group.FG Q :=
  Group.fg_iff.mpr ⟨_,Q_generators,(Set.finite_singleton _).insert _⟩

instance circleDOrder : IsStrictOrderedRing D :=
  Function.Injective.isStrictOrderedRing (fun x : D => (x:ℚ))
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

instance circleDFloor : FloorRing D :=
  FloorRing.ofFloor D (fun x => ⌊(x:ℚ)⌋) (by
    intro n x
    change ((n:D):ℚ) ≤ (x:ℚ) ↔ n ≤ ⌊(x:ℚ)⌋
    rw [Subring.coe_intCast, Int.le_floor])

theorem t_int (g : T) (x : D) (n : ℤ) : g.val (x+n) = g.val x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [Int.cast_add,Int.cast_one,← add_assoc,g.property.1,ih,add_assoc]
  | pred i ih =>
    rw [Int.cast_sub,Int.cast_one]
    apply add_right_cancel (b:=(1:D))
    rw [← g.property.1,add_assoc,sub_add_cancel,ih,add_assoc,sub_add_cancel]

theorem t_ext {g h : T} (he : ∀ x : D, 0 ≤ x → x ≤ 1 → g.val x = h.val x) : g = h := by
  apply Subtype.ext
  apply OrderIso.ext
  funext x
  have eq := he (x-⌊x⌋) (sub_nonneg.mpr (Int.floor_le x))
    (by linarith [Int.lt_floor_add_one x])
  have hg := t_int g (x-⌊x⌋) ⌊x⌋
  have hh := t_int h (x-⌊x⌋) ⌊x⌋
  rw [sub_add_cancel,eq] at hg
  rw [sub_add_cancel] at hh
  exact hg.trans hh.symm

def shiftD (a : D) : D ≃o D where
  toFun x := x + a
  invFun x := x - a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a
  map_rel_iff' := by intro x y; simp

theorem shiftD_pl (a : D) : PL (shiftD a) := by
  refine ⟨∅,fun x y _ _ => ⟨0,fun z _ _ => ?_⟩⟩
  change (z:ℚ) + (a:ℚ) - ((x:ℚ) + (a:ℚ)) = _
  rw [zpow_zero,one_mul,add_sub_add_right_eq_sub]

def translate (a : D) : T :=
  ⟨shiftD a,fun x => add_right_comm x 1 a,fun _ => ⟨_,shiftD_pl a,fun _ _ _ => rfl⟩⟩

theorem translate_apply (a x : D) : (translate a).val x = x+a := rfl

def mirrorD (g : D ≃o D) : D ≃o D where
  toFun x := -g (-x)
  invFun x := -g.symm (-x)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  map_rel_iff' := by intro x y; simp

theorem mirrorD_pl {g : D ≃o D} (hg : PL g) : PL (mirrorD g) := by
  classical
  obtain ⟨s,hs⟩ := hg
  refine ⟨s.image Neg.neg, fun x y hxy hfree => ?_⟩
  obtain ⟨k,hk⟩ := hs (-y) (-x) (neg_lt_neg hxy) (by
    intro z hz h
    apply hfree (-z) (mem_image_of_mem Neg.neg hz)
    exact ⟨lt_neg.mpr h.2,neg_lt.mpr h.1⟩)
  refine ⟨k,fun z hxz hzy => ?_⟩
  have ha := hk (-x) (neg_le_neg hxy.le) le_rfl
  have hb := hk (-z) (neg_le_neg hzy) (neg_le_neg hxz)
  change -(g (-z) : ℚ) - -(g (-x) : ℚ) = _
  simp only [Subring.coe_neg] at ha hb
  linear_combination ha - hb

/-- Conjugation by reflection of the line. -/
def reflect : T →* T where
  toFun g := ⟨mirrorD g.val, by
    constructor
    · intro x
      change -g.val (-(x+1)) = -g.val (-x) + 1
      have hh := g.property.1 (-(x+1))
      rw [show -(x+1)+1 = -x by ring] at hh
      rw [hh]
      ring
    · intro a
      obtain ⟨u,hu,eu⟩ := g.property.2 (-(a+1))
      refine ⟨mirrorD u,mirrorD_pl hu,fun x hx hx' => ?_⟩
      change -g.val (-x) = -u (-x)
      rw [eu _ (neg_le_neg hx') (by linarith)]⟩
  map_one' := by
    apply t_ext
    intro x _ _
    exact neg_neg x
  map_mul' g h := by
    apply t_ext
    intro x _ _
    change -g.val (h.val (-x)) = -g.val (- -h.val (-x))
    rw [neg_neg]

theorem reflect_apply (g : T) (x : D) : (reflect g).val x = -g.val (-x) := rfl

def perFun (f : F) (x : D) : D := f.val (x-⌊x⌋) + ⌊x⌋

theorem per_at (f : F) (n : ℤ) (x : D) (hl : (n:D) ≤ x) (hu : x ≤ n+1) :
    perFun f x = f.val (x-n) + n := by
  unfold perFun
  rcases hu.eq_or_lt with rfl|h
  · have he : ⌊(n:D)+1⌋ = n+1 := by
      rw [← Int.cast_one (R:=D),← Int.cast_add, Int.floor_intCast]
    rw [he, Int.cast_add, Int.cast_one, sub_self, fixes_zero, zero_add,
      add_sub_cancel_left, fixes_one, add_comm]
  · rw [Int.floor_eq_iff.mpr ⟨hl,h⟩]

theorem per_bounds (f : F) (x : D) :
    (⌊x⌋:D) ≤ perFun f x ∧ perFun f x < (⌊x⌋:D) + 1 := by
  have ha : 0 ≤ x-(⌊x⌋:D) := sub_nonneg.mpr (Int.floor_le x)
  have hb : x-(⌊x⌋:D) < 1 := by linarith [Int.lt_floor_add_one x]
  have hc := f.val.monotone ha
  have hd := f.val.strictMono hb
  rw [fixes_zero] at hc
  rw [fixes_one] at hd
  unfold perFun
  constructor <;> linarith

theorem per_mono (f : F) : StrictMono (perFun f) := by
  intro x y h
  rcases (Int.floor_mono h.le).eq_or_lt with he|he
  · unfold perFun
    rw [he]
    exact add_lt_add_left (f.val.strictMono (sub_lt_sub_right h _)) _
  · have h' : (⌊x⌋:D)+1 ≤ (⌊y⌋:D) := by
      exact_mod_cast (show ⌊x⌋+1 ≤ ⌊y⌋ by omega)
    exact (per_bounds f x).2.trans_le (h'.trans (per_bounds f y).1)

theorem per_inv (f : F) (x : D) : perFun f⁻¹ (perFun f x) = x := by
  rw [per_at _ ⌊x⌋ _ (per_bounds f x).1 (per_bounds f x).2.le]
  unfold perFun
  rw [add_sub_cancel_right]
  change f.val.symm (f.val (x-⌊x⌋)) + ⌊x⌋ = x
  rw [f.val.symm_apply_apply,sub_add_cancel]

def perIso (f : F) : D ≃o D where
  toFun := perFun f
  invFun := perFun f⁻¹
  left_inv := per_inv f
  right_inv x := by simpa using per_inv f⁻¹ x
  map_rel_iff' := (per_mono f).le_iff_le

theorem per_member (f : F) : perIso f ∈ T := by
  constructor
  · intro x
    change perFun f (x+1) = perFun f x + 1
    unfold perFun
    rw [Int.floor_add_one,Int.cast_add,Int.cast_one,add_sub_add_right_eq_sub,add_assoc]
  · intro a
    let u (t : D) := shiftD t * f.val * (shiftD t)⁻¹
    have hu (t : D) : PL (u t) :=
      pl_mul (pl_mul (shiftD_pl t) f.property.1) (pl_inv (shiftD_pl t))
    let n := ⌊a⌋
    let r : D := n + 1
    have he : u n r = u r r := by
      change f.val (r-n) + n = f.val (r-r) + r
      dsimp only [r]
      rw [add_sub_cancel_left,sub_self,fixes_one,fixes_zero,zero_add,add_comm]
    obtain ⟨g,hg,gl,gr⟩ := stitch (hu n) (hu r) r he
    refine ⟨g,hg,fun x hx hx' => ?_⟩
    rcases le_total x r with h|h
    · rw [gl _ h]
      exact per_at f n x ((Int.floor_le a).trans hx) h
    · rw [gr _ h]
      have eq : r = ((n+1:ℤ):D) := by simp [r]
      rw [eq]
      apply per_at
      · rwa [← eq]
      · rw [← eq]
        exact hx'.trans (add_le_add_left (Int.lt_floor_add_one a).le _)

theorem per_unit (f : F) (x : D) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    perIso f x = f.val x := by
  change perFun f x = _
  rw [per_at f 0 x (by simpa using hx) (by simpa using hx')]
  simp

/-- Extend the interval action to each integer translate of the unit interval. -/
def periodize : F →* T where
  toFun f := ⟨perIso f,per_member f⟩
  map_one' := by
    apply t_ext
    intro x hx hx'
    exact per_unit 1 x hx hx'
  map_mul' f g := by
    apply t_ext
    intro x hx hx'
    change perIso (f*g) x = perIso f (perIso g x)
    rw [per_unit _ _ hx hx',per_unit g _ hx hx',per_unit f]
    · rfl
    · exact (fixes_zero g).symm.le.trans (g.val.monotone hx)
    · exact (g.val.monotone hx').trans (fixes_one g).le

theorem periodize_apply (f : F) (x : D) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (periodize f).val x = f.val x := per_unit f x hx hx'

/-- The elements fixing the origin are the periodic extensions of elements
of the interval group. -/
theorem periodize_range (g : T) (hg : g.val 0 = 0) : ∃ f : F, periodize f = g := by
  have hh : g.val 1 = 1 := by simpa [hg] using g.property.1 0
  obtain ⟨u,hu,eu⟩ := g.property.2 0
  rw [zero_add] at eu
  obtain ⟨v,hv,vl,vr⟩ := stitch pl_one hu 0
    (show (0:D) = u 0 from hg.symm.trans (eu 0 le_rfl zero_le_one))
  have he : v 1 = (1 : D ≃o D) 1 :=
    (vr 1 zero_le_one).trans ((eu 1 zero_le_one le_rfl).symm.trans hh)
  obtain ⟨w,hw,wl,wr⟩ := stitch hv pl_one 1 he
  have supp : Supported w 0 1 := by
    intro x hx
    rcases hx with hx|hx
    · exact (wl x (hx.trans zero_le_one)).trans (vl x hx)
    · exact wr x hx
  let f : F := ⟨w,hw,supp⟩
  refine ⟨f,t_ext (fun x hx hx' => ?_)⟩
  rw [periodize_apply f x hx hx']
  exact (wl x hx').trans ((vr x hx).trans (eu x hx hx').symm)

theorem periodize_injective : Injective periodize := by
  intro f g e
  apply Subtype.ext
  apply OrderIso.ext
  funext x
  by_cases h : x ≤ 0 ∨ 1 ≤ x
  · exact (f.property.2 x h).trans (g.property.2 x h).symm
  push Not at h
  rw [← periodize_apply f x h.1.le h.2.le, ← periodize_apply g x h.1.le h.2.le, e]

/-- Circle points represented in one half-open dyadic interval. -/
abbrev CX := Set.Ico (0 : D) 1

def pt (x : D) : CX :=
  ⟨x - (⌊x⌋ : D), Int.fract_nonneg x, Int.fract_lt_one x⟩

theorem pt_of_mem (x : D) (hx : 0 ≤ x) (hx' : x < 1) : (pt x).val = x := by
  exact Int.fract_eq_self.mpr ⟨hx,hx'⟩

theorem pt_val (x : CX) : pt x.val = x :=
  Subtype.ext (pt_of_mem _ x.property.1 x.property.2)

theorem pt_add_int (x : D) (n : ℤ) : pt (x+n) = pt x := by
  apply Subtype.ext
  exact Int.fract_add_intCast x n

theorem pt_add_one (x : D) : pt (x+1) = pt x := by
  simpa only [Int.cast_one] using pt_add_int x 1

theorem pt_repr (x : D) : (pt x).val = x + ((-⌊x⌋ : ℤ) : D) := by
  rw [Int.cast_neg,←sub_eq_add_neg]
  rfl

theorem pt_add (x y : D) : pt ((pt x).val + y) = pt (x + y) := by
  rw [pt_repr,add_right_comm,pt_add_int]

theorem pt_neg (x : D) : pt (-(pt x).val) = pt (-x) := by
  rw [pt_repr,neg_add,←Int.cast_neg,pt_add_int]

theorem pt_act (g : T) (x : D) : pt (g.val (pt x).val) = pt (g.val x) := by
  rw [pt_repr,t_int,pt_add_int]

def act (g : T) : CX ≃ CX where
  toFun x := pt (g.val x.val)
  invFun x := pt ((g⁻¹).val x.val)
  left_inv x := by
    dsimp only
    rw [pt_act]
    change pt (g.val.symm (g.val x.val)) = x
    rw [g.val.symm_apply_apply,pt_val]
  right_inv x := by
    dsimp only
    rw [pt_act]
    change pt (g.val (g.val.symm x.val)) = x
    rw [g.val.apply_symm_apply,pt_val]

theorem act_pt (g : T) (x : D) : act g (pt x) = pt (g.val x) := pt_act g x

theorem act_mul (g h : T) (x : CX) : act (g*h) x = act g (act h x) :=
  (pt_act g (h.val x.val)).symm

theorem act_one (x : CX) : act 1 x = x := pt_val x

theorem transitive (x y : CX) : ∃ g : T, act g x = y := by
  refine ⟨translate (y.val - x.val),?_⟩
  change pt (x.val + (y.val - x.val)) = y
  rw [add_sub_cancel,pt_val]

def negC : CX ≃ CX where
  toFun x := pt (-x.val)
  invFun x := pt (-x.val)
  left_inv x := by dsimp only; rw [pt_neg,neg_neg,pt_val]
  right_inv x := by dsimp only; rw [pt_neg,neg_neg,pt_val]

theorem negC_pt (x : D) : negC (pt x) = pt (-x) := pt_neg x
theorem negC_negC (x : CX) : negC (negC x) = x := negC.symm_apply_apply x

theorem negC_act (g : T) (x : CX) : negC (act g x) = act (reflect g) (negC x) := by
  change negC (pt (g.val x.val)) = act (reflect g) (pt (-x.val))
  rw [negC_pt,act_pt,reflect_apply,neg_neg]

def point (r : CX) (x : Points) : CX := pt (r.val + x.val)

theorem point_inj (r : CX) : Injective (point r) := by
  have he (x : Points) : (pt ((point r x).val + (-r.val))).val = x.val := by
    unfold point
    rw [pt_add,add_right_comm,add_neg_cancel,zero_add]
    exact pt_of_mem _ x.property.1.le x.property.2
  intro x y h
  exact Subtype.ext ((he x).symm.trans (by rw [h,he]))

def rev (x : Points) : Points :=
  ⟨1 - x.val, sub_pos.mpr x.property.2, sub_lt_self _ x.property.1⟩

theorem rev_rev (x : Points) : rev (rev x) = x := by
  apply Subtype.ext
  change 1 - (1 - x.val) = x.val
  exact sub_sub_cancel _ _

theorem rev_lt_rev (x y : Points) : rev x < rev y ↔ y < x := by
  change 1 - x.val < 1 - y.val ↔ y.val < x.val
  exact sub_lt_sub_iff_left _

theorem negC_point (r : CX) (x : Points) : negC (point r x) = point (negC r) (rev x) := by
  unfold point
  rw [negC_pt]
  change pt (-(r.val + x.val)) = pt ((pt (-r.val)).val + (1 - x.val))
  rw [pt_add,show -r.val + (1-x.val) = -(r.val+x.val)+1 by ring,pt_add_one]

/-- Relative coordinate in the interval cut at the moving point. -/
def displacement (g : T) (r : CX) (x : Points) : Points := by
  refine ⟨g.val (r.val + x.val) - g.val r.val,sub_pos.mpr ?_,?_⟩
  · exact g.val.strictMono (lt_add_of_pos_right _ x.property.1)
  · have ht := g.val.strictMono (add_lt_add_right x.property.2 r.val)
    rw [g.property.1] at ht
    exact sub_lt_iff_lt_add'.mpr ht

theorem act_displacement (g : T) (r : CX) (x : Points) :
    act g (point r x) = point (act g r) (displacement g r x) := by
  unfold point
  rw [act_pt]
  change pt _ = pt ((pt (g.val r.val)).val + (g.val (r.val + x.val) - g.val r.val))
  rw [pt_add,add_sub_cancel]

theorem displacement_mul (g h : T) (r : CX) (x : Points) :
    displacement (g*h) r x = displacement g (act h r) (displacement h r x) := by
  apply point_inj (act (g*h) r)
  rw [← act_displacement,act_mul,act_mul,act_displacement h,act_displacement g]

theorem displacement_one (r : CX) (x : Points) : displacement 1 r x = x := by
  apply Subtype.ext
  change r.val + x.val - r.val = x.val
  exact add_sub_cancel_left _ _

/-- The order cocycle of the cut circle, expressed on a fixed open interval. -/
def localMap (g : T) (r : CX) : Points ≃o Points where
  toFun := displacement g r
  invFun := displacement g⁻¹ (act g r)
  left_inv x := by
    rw [← displacement_mul,inv_mul_cancel,displacement_one]
  right_inv x := by
    have h := displacement_mul g g⁻¹ (act g r) x
    rw [mul_inv_cancel,displacement_one,← act_mul,inv_mul_cancel,act_one] at h
    exact h.symm
  map_rel_iff' := by
    intro x y
    change g.val (r.val + x.val) - g.val r.val ≤ g.val (r.val + y.val) - g.val r.val ↔
      x.val ≤ y.val
    rw [sub_le_sub_iff_right,g.val.le_iff_le,add_le_add_iff_left]

theorem act_point (g : T) (r : CX) (x : Points) :
    act g (point r x) = point (act g r) (localMap g r x) := act_displacement g r x

theorem local_mul (g h : T) (r : CX) (x : Points) :
    localMap (g*h) r x = localMap g (act h r) (localMap h r x) := displacement_mul g h r x

theorem local_one (r : CX) (x : Points) : localMap 1 r x = x := displacement_one r x

theorem local_reflect (g : T) (r : CX) (x : Points) :
    rev (localMap g r x) = localMap (reflect g) (negC r) (rev x) := by
  apply point_inj (negC (act g r))
  rw [← negC_point,← act_point,negC_act,negC_point,act_point,negC_act]

/-- Integer translates are powers of the unit translation. -/
private theorem translate_int (n : ℤ) : translate n = translate 1 ^ n := by
  induction n using Int.induction_on with
  | zero =>
    rw [Int.cast_zero,zpow_zero]
    apply t_ext
    intro x _ _
    exact add_zero x
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,zpow_add,zpow_one,← ih]
    apply t_ext
    intro x _ _
    change x + ((i:D)+1) = x + 1 + (i:D)
    rw [add_comm (i:D),add_assoc]
  | pred i ih =>
    rw [Int.cast_sub,Int.cast_one,zpow_sub,zpow_one,← ih]
    apply eq_mul_inv_iff_mul_eq.mpr
    apply t_ext
    intro x _ _
    change x + 1 + (((-↑i : ℤ):D)-1) = x + (((-↑i : ℤ):D))
    ring

/-- A half-translation and the two interval generators suffice. The
half-translation reaches an interior point, from which the interval
group reaches every interior point. Its square gives the deck shift. -/
theorem T_generators : ∃ a b c : T, Subgroup.closure ({a,b,c} : Set T) = ⊤ := by
  let t : D := ⟨1/2,Subring.subset_closure (Set.mem_singleton _)⟩
  have ht : 0 < t ∧ t < 1 := by
    change (0:ℚ) < 1/2 ∧ (1:ℚ)/2 < 1
    norm_num
  obtain ⟨a,b,hgen⟩ := two_generators
  let K := Subgroup.closure ({periodize a,periodize b,translate t} : Set T)
  have hper (g : F) : periodize g ∈ K := by
    have hle : Subgroup.closure ({a,b} : Set F) ≤ K.comap periodize := by
      apply (Subgroup.closure_le _).mpr
      intro x hx
      change periodize x ∈ K
      apply Subgroup.subset_closure
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl|rfl <;> simp
    rw [hgen] at hle
    exact hle (Subgroup.mem_top g)
  have htK : translate t ∈ K := Subgroup.subset_closure (by simp)
  have h1 : translate 1 ∈ K := by
    have e : translate 1 = translate t * translate t := by
      apply t_ext
      intro x _ _
      change x + 1 = x + t + t
      rw [add_assoc,show t+t = 1 by
        apply Subtype.ext
        change (1:ℚ)/2 + 1/2 = 1
        norm_num]
    rw [e]
    exact K.mul_mem htK htK
  have interior (x : D) (hx : 0 ≤ x) (hx' : x < 1) :
      ∃ k ∈ K, k.val 0 = x := by
    rcases hx.eq_or_lt with rfl|h
    · exact ⟨1,K.one_mem,rfl⟩
    obtain ⟨f,hf⟩ := interpolate (fun _ : Unit => ⟨t,ht⟩)
      (fun _ => ⟨x,h,hx'⟩) (by simp)
    refine ⟨periodize f * translate t,K.mul_mem (hper f) htK,?_⟩
    change (periodize f).val (0+t) = x
    rw [zero_add,periodize_apply f t ht.1.le ht.2.le]
    exact congrArg Subtype.val (hf ())
  have full (x : D) : ∃ k ∈ K, k.val 0 = x := by
    obtain ⟨u,hu,e⟩ := interior (x-⌊x⌋) (Int.fract_nonneg x) (Int.fract_lt_one x)
    refine ⟨translate ⌊x⌋ * u, K.mul_mem ?_ hu, ?_⟩
    · rw [translate_int]
      exact K.zpow_mem h1 _
    · change u.val 0 + ⌊x⌋ = x
      rw [e,sub_add_cancel]
  refine ⟨periodize a,periodize b,translate t,top_unique (fun g _ => ?_)⟩
  obtain ⟨u,hu,he⟩ := full (g.val 0)
  obtain ⟨f,hf⟩ := periodize_range (u⁻¹*g) (by
    change u.val.symm (g.val 0) = 0
    rw [← he,u.val.symm_apply_apply])
  have hg := K.mul_mem hu (hper f)
  rwa [hf,mul_inv_cancel_left] at hg

theorem T_fg : Group.FG T := by
  obtain ⟨a,b,c,h⟩ := T_generators
  exact Group.fg_iff.mpr ⟨{a,b,c},h,((Set.finite_singleton _).insert _).insert _⟩

/-- An affine rule on a subinterval of one period holds on every integral
translate, with its value shifted by the same integer. -/
private theorem step_rule (f : F) (p : D) {l r : ℚ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (u : ℚ → ℚ)
    (hu : ∀ x : D, l ≤ (x:ℚ) → (x:ℚ) ≤ r → (f.val x : ℚ) = u x)
    (n : ℤ) (x : D) (h1 : l ≤ (x:ℚ) - n) (h2 : (x:ℚ) - n ≤ r) :
    ((translate p * periodize f).val x : ℚ) = u ((x:ℚ) - n) + (p:ℚ) + n := by
  let y : D := x - n
  have ey : (y:ℚ) = (x:ℚ) - n := by simp [y]
  have hlo : l ≤ (y:ℚ) := ey.symm ▸ h1
  have hhi : (y:ℚ) ≤ r := ey.symm ▸ h2
  have h0 : (0:D) ≤ y := hl.trans hlo
  have h3 : y ≤ (1:D) := hhi.trans hr
  have he := t_int (translate p * periodize f) y n
  rw [show y + n = x from sub_add_cancel _ _] at he
  rw [he]
  change ((periodize f).val y + p + (n:D):D).val = _
  rw [periodize_apply _ _ h0 h3]
  simp only [Subring.coe_add,Subring.coe_intCast,hu y hlo hhi,ey]

private def halfShift : D := powTwo (-1)
private def fiveEighths : D := powTwo (-1) + powTwo (-3)

private theorem cube_first {f : F} (hf : Rot f) :
    let g := translate halfShift * periodize f
    g * (g*g) = translate (1+1) := by
  let g := translate halfShift * periodize f
  have hp : (halfShift:ℚ) = 1/2 := by
    change (2:ℚ)^(-1:ℤ) = 1/2
    norm_num
  have a := step_rule f halfShift (l:=0) (r:=1/4) (by norm_num) (by norm_num)
    (fun x => 2*x) (by
      intro x h0 h1
      rw [hf.1 x (4*x) (by linarith) (by linarith) (by ring)]
      ring)
  have b := step_rule f halfShift (l:=1/4) (r:=1/2) (by norm_num) (by norm_num)
    (fun x => x+1/4) (by
      intro x h0 h1
      rw [hf.2.1 x (4*x-1) (by linarith) (by linarith) (by ring)]
      ring)
  have c := step_rule f halfShift (l:=1/2) (r:=1) (by norm_num) (by norm_num)
    (fun x => (x+1)/2) (by
      intro x h0 h1
      rw [hf.2.2 x (2*x-1) (by linarith) (by linarith) (by ring)]
      ring)
  rw [hp] at a b c
  apply t_ext
  intro x hx hx'
  change (0:ℚ) ≤ (x:ℚ) at hx
  change (x:ℚ) ≤ 1 at hx'
  apply Subtype.ext
  change (g.val (g.val (g.val x)):ℚ) = (x:ℚ) + (1+1)
  rcases le_total (x:ℚ) (1/4) with hi|hx
  · have h1 := a 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := c 0 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := b 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  rcases le_total (x:ℚ) (1/2) with hi|hx
  · have h1 := b 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := a 1 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := c 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  have hi := hx'
  have h1 := c 0 x (by norm_num; linarith) (by norm_num; linarith)
  have h2 := b 1 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
  have h3 := a 2 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
  linarith

private theorem cube_second {f : F} (hf : Rot f) :
    let g := translate fiveEighths * periodize (liftRight f)
    g * (g*g) = translate (1+1) := by
  let g := translate fiveEighths * periodize (liftRight f)
  have hp : (fiveEighths:ℚ) = 5/8 := by
    change (2:ℚ)^(-1:ℤ) + (2:ℚ)^(-3:ℤ) = 5/8
    norm_num
  have a := step_rule (liftRight f) fiveEighths (l:=0) (r:=1/2)
    (by norm_num) (by norm_num) (fun x => x)
    (fun x _ h1 => congrArg Subtype.val (lift_left f x h1))
  have b := step_rule (liftRight f) fiveEighths (l:=1/2) (r:=5/8)
    (by norm_num) (by norm_num) (fun x => 2*x-1/2) (by
      intro x h0 h1
      rw [lift_span hf.1 x (8*x-4) (by linarith) (by linarith) (by ring)]
      ring)
  have c := step_rule (liftRight f) fiveEighths (l:=5/8) (r:=3/4)
    (by norm_num) (by norm_num) (fun x => x+1/8) (by
      intro x h0 h1
      rw [lift_span hf.2.1 x (8*x-5) (by linarith) (by linarith) (by ring)]
      ring)
  have d := step_rule (liftRight f) fiveEighths (l:=3/4) (r:=1)
    (by norm_num) (by norm_num) (fun x => (x+1)/2) (by
      intro x h0 h1
      rw [lift_span hf.2.2 x (4*x-3) (by linarith) (by linarith) (by ring)]
      ring)
  rw [hp] at a b c d
  apply t_ext
  intro x hx hx'
  change (0:ℚ) ≤ (x:ℚ) at hx
  change (x:ℚ) ≤ 1 at hx'
  apply Subtype.ext
  change (g.val (g.val (g.val x)):ℚ) = (x:ℚ) + (1+1)
  rcases le_total (x:ℚ) (1/8) with hi|hx
  · have h1 := a 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := c 0 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := a 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  rcases le_total (x:ℚ) (3/8) with hi|hx
  · have h1 := a 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := d 0 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := b 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  rcases le_total (x:ℚ) (1/2) with hi|hx
  · have h1 := a 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := a 1 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := c 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  rcases le_total (x:ℚ) (5/8) with hi|hx
  · have h1 := b 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := a 1 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := d 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  rcases le_total (x:ℚ) (3/4) with hi|hx
  · have h1 := c 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := a 1 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := a 2 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  have hi := hx'
  have h1 := d 0 x (by norm_num; linarith) (by norm_num; linarith)
  have h2 := b 1 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
  have h3 := a 2 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
  linarith

/-- A real character killing all translations kills the full lift group.
Both interval generators become cube roots of translation by two after
a suitable change of origin in their target. -/
theorem T_vanish (χ : T → ℝ) (h : ∀ x y, χ (x*y) = χ x + χ y)
    (htr : ∀ a, χ (translate a) = 0) (x : T) : χ x = 0 := by
  have ho : χ 1 = 0 := by
    have he := h 1 1
    rw [one_mul] at he
    linarith
  let ρ : F →* Multiplicative ℝ := {
    toFun := fun g => Multiplicative.ofAdd (χ (periodize g))
    map_one' := by rw [map_one,ho];rfl
    map_mul' := by
      intro g f
      rw [map_mul,h]
      rfl }
  have kill (a : D) (g : F)
      (hc : let u := translate a * periodize g
            u * (u*u) = translate (1+1)) : g ∈ ρ.ker := by
    change χ (periodize g) = 0
    have he := congrArg χ hc
    simp only [h,htr] at he
    linarith
  obtain ⟨f,hf⟩ := rotation
  have hsub : RotSub f ≤ ρ.ker := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    rcases hz with hz|hz
    · rw [show z = f from hz]
      exact kill halfShift f (cube_first hf)
    · rw [show z = liftRight f from hz]
      exact kill fiveEighths (liftRight f) (cube_second hf)
  obtain ⟨g,hg⟩ := periodize_range (translate (-x.val 0) * x) (by
    change x.val 0 + -x.val 0 = 0
    exact add_neg_cancel _)
  have hz : χ (periodize g) = 0 := hsub (generated_by_rotation hf g)
  rw [hg,h,htr,zero_add] at hz
  exact hz

/-- A reflection-invariant character vanishes on every translation, hence
on the whole group of lifts. -/
theorem reflection_vanish (χ : T → ℝ) (h : ∀ x y, χ (x*y) = χ x + χ y)
    (hr : ∀ g, χ (reflect g) = χ g) (x : T) : χ x = 0 := by
  apply T_vanish χ h _ x
  intro a
  have he : reflect (translate a) * translate a = 1 := by
    apply t_ext
    intro y _ _
    change -(-(y + a) + a) = y
    ring
  have ho := h 1 1
  rw [one_mul] at ho
  have hi := h (reflect (translate a)) (translate a)
  rw [he,hr] at hi
  linarith

private def quarterShift : D := powTwo (-2)

set_option maxHeartbeats 800000 in
private theorem fifth_first {f : F} (hf : Rot f) :
    let g := translate quarterShift * periodize f
    g * (g * (g * (g*g))) = translate (1+1) := by
  let g := translate quarterShift * periodize f
  have hp : (quarterShift:ℚ) = 1/4 := by
    change (2:ℚ)^(-2:ℤ) = 1/4
    norm_num
  have a := step_rule f quarterShift (l:=0) (r:=1/4) (by norm_num) (by norm_num)
    (fun x => 2*x) (by
      intro x h0 h1
      rw [hf.1 x (4*x) (by linarith) (by linarith) (by ring)]
      ring)
  have b := step_rule f quarterShift (l:=1/4) (r:=1/2) (by norm_num) (by norm_num)
    (fun x => x+1/4) (by
      intro x h0 h1
      rw [hf.2.1 x (4*x-1) (by linarith) (by linarith) (by ring)]
      ring)
  have c := step_rule f quarterShift (l:=1/2) (r:=1) (by norm_num) (by norm_num)
    (fun x => (x+1)/2) (by
      intro x h0 h1
      rw [hf.2.2 x (2*x-1) (by linarith) (by linarith) (by ring)]
      ring)
  rw [hp] at a b c
  apply t_ext
  intro x hx hx'
  change (0:ℚ) ≤ (x:ℚ) at hx
  change (x:ℚ) ≤ 1 at hx'
  apply Subtype.ext
  change (g.val (g.val (g.val (g.val (g.val x)))):ℚ) = (x:ℚ) + (1+1)
  rcases le_total (x:ℚ) (1/8) with hi|hx
  · have h1 := a 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := b 0 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := c 0 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    have h4 := a 1 (g.val (g.val (g.val x))) (by norm_num; linarith) (by norm_num; linarith)
    have h5 := c 1 (g.val (g.val (g.val (g.val x)))) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  rcases le_total (x:ℚ) (1/4) with hi|hx
  · have h1 := a 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := c 0 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := a 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    have h4 := b 1 (g.val (g.val (g.val x))) (by norm_num; linarith) (by norm_num; linarith)
    have h5 := c 1 (g.val (g.val (g.val (g.val x)))) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  rcases le_total (x:ℚ) (1/2) with hi|hx
  · have h1 := b 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := c 0 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := a 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    have h4 := c 1 (g.val (g.val (g.val x))) (by norm_num; linarith) (by norm_num; linarith)
    have h5 := a 2 (g.val (g.val (g.val (g.val x)))) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  rcases le_total (x:ℚ) (3/4) with hi|hx
  · have h1 := c 0 x (by norm_num; linarith) (by norm_num; linarith)
    have h2 := a 1 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
    have h3 := b 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
    have h4 := c 1 (g.val (g.val (g.val x))) (by norm_num; linarith) (by norm_num; linarith)
    have h5 := a 2 (g.val (g.val (g.val (g.val x)))) (by norm_num; linarith) (by norm_num; linarith)
    linarith
  have hi := hx'
  have h1 := c 0 x (by norm_num; linarith) (by norm_num; linarith)
  have h2 := a 1 (g.val x) (by norm_num; linarith) (by norm_num; linarith)
  have h3 := c 1 (g.val (g.val x)) (by norm_num; linarith) (by norm_num; linarith)
  have h4 := a 2 (g.val (g.val (g.val x))) (by norm_num; linarith) (by norm_num; linarith)
  have h5 := b 2 (g.val (g.val (g.val (g.val x)))) (by norm_num; linarith) (by norm_num; linarith)
  linarith

/-- The lifted group itself admits no nonzero real character. In addition
to the two cubes we use a fifth power of the translated first generator. -/
theorem no_lift_character (χ : T → ℝ) (h : ∀ x y, χ (x*y) = χ x + χ y)
    (x : T) : χ x = 0 := by
  have hadd (a b : D) : χ (translate (a+b)) = χ (translate a) + χ (translate b) := by
    have he : translate (a+b) = translate a * translate b := by
      apply t_ext
      intro y _ _
      change y + (a+b) = y + b + a
      ring
    rw [he,h]
  have zero : χ (translate 0) = 0 := by
    have h0 := hadd 0 0
    rw [zero_add] at h0
    linarith
  obtain ⟨f,hf⟩ := rotation
  have one : χ (translate 1) = 0 := by
    have ha := congrArg χ (cube_first hf)
    have hb := congrArg χ (fifth_first hf)
    simp only [h,hadd] at ha hb
    have hq := hadd quarterShift quarterShift
    have hh := hadd halfShift halfShift
    have eq : quarterShift + quarterShift = halfShift := by
      apply Subtype.ext
      change (2:ℚ)^(-2:ℤ) + (2:ℚ)^(-2:ℤ) = 2^(-1:ℤ)
      norm_num
    have eh : halfShift + halfShift = 1 := by
      apply Subtype.ext
      change (2:ℚ)^(-1:ℤ) + (2:ℚ)^(-1:ℤ) = 1
      norm_num
    rw [eq] at hq
    rw [eh] at hh
    linarith
  have whole (n : ℕ) : χ (translate (n:D)) = 0 := by
    induction n with
    | zero => simpa using zero
    | succ n ih => rw [Nat.cast_succ,hadd,ih,one,add_zero]
  have integer (z : ℤ) : χ (translate (z:D)) = 0 := by
    cases z with
    | ofNat n => exact_mod_cast whole n
    | negSucc n =>
      have e := hadd (Int.negSucc n : D) ((n+1:ℕ):D)
      rw [show (Int.negSucc n : D) + ((n+1:ℕ):D) = 0 by simp,zero,whole,add_zero] at e
      exact e.symm
  have twice (a : D) (n : ℕ) : χ (translate (a*2^n)) = 2^n * χ (translate a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,←mul_assoc,mul_two,hadd,ih,pow_succ]
      ring
  apply T_vanish χ h _ x
  intro a
  obtain ⟨n,z,he⟩ := clear_denominator a
  have eq : a * 2^n = (z:D) := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_intCast]
    rw [show ((2:D):ℚ) = (2:ℚ) by rw [← (one_add_one_eq_two : (1:D) + 1 = 2),Subring.coe_add,Subring.coe_one,one_add_one_eq_two]]
    exact he
  have ht := twice a n
  rw [eq,integer] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ (by norm_num))

def gaugeAction : T →* MulAut (Multiplicative (CX →₀ ℤ)) where
  toFun g := AddEquiv.toMultiplicative (Finsupp.domCongr (act g))
  map_one' := by
    have h : act 1 = Equiv.refl CX := Equiv.ext act_one
    rw [h, Finsupp.domCongr_refl]
    rfl
  map_mul' g k := by
    have h : act (g*k) = (act k).trans (act g) := Equiv.ext (act_mul g k)
    rw [h, ← Finsupp.domCongr_trans]
    rfl

abbrev Lamps := Multiplicative (CX →₀ ℤ) ⋊[gaugeAction] T
abbrev ActorsC (d:ℕ) := Lamps × Multiplicative (Vec d)

def flipAct (g:ActorsC d) : ActorsC d :=
  (⟨(Multiplicative.ofAdd (Finsupp.domCongr negC g.1.left.toAdd))⁻¹,reflect g.1.right⟩,g.2)

theorem lamp_mul (g h:ActorsC d) (x:CX) :
    (g*h).1.left.toAdd x = g.1.left.toAdd x + h.1.left.toAdd ((act g.1.right).symm x) := by
  change g.1.left.toAdd x + Finsupp.domCongr (act g.1.right) h.1.left.toAdd x = _
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]

theorem flip_lamp (g:ActorsC d) (x:CX) :
    (flipAct g).1.left.toAdd (negC x) = - g.1.left.toAdd x := by
  change -(Finsupp.domCongr negC g.1.left.toAdd (negC x)) = _
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]

theorem flipAct_mul (g h : ActorsC d) : flipAct (g*h) = flipAct g * flipAct h := by
  refine Prod.ext (SemidirectProduct.ext ?_ (map_mul reflect _ _)) rfl
  apply Multiplicative.toAdd.injective
  ext x
  obtain ⟨x,rfl⟩ := negC.surjective x
  have hm : (act (flipAct g).1.right).symm (negC x) =
      negC ((act g.1.right).symm x) := by
    apply (act (reflect g.1.right)).injective
    rw [← negC_act, Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply _ _
  rw [flip_lamp,lamp_mul,lamp_mul,hm,flip_lamp,flip_lamp]
  omega

theorem flipAct_flipAct (g : ActorsC d) : flipAct (flipAct g) = g := by
  refine Prod.ext (SemidirectProduct.ext ?_ ?_) rfl
  · apply Multiplicative.toAdd.injective
    ext x
    have e := flip_lamp (flipAct g) (negC x)
    rwa [negC_negC,flip_lamp,neg_neg] at e
  · apply Subtype.ext
    apply OrderIso.ext
    funext x
    change - - g.1.right.val (- - x) = g.1.right.val x
    simp

/-- The transitive circle action needs only one lamp generator. -/
theorem lamps_fg : Group.FG Lamps := by
  have ht : Group.FG T := T_fg
  let gen : CX → Multiplicative (CX →₀ ℤ) := fun x => Multiplicative.ofAdd (Finsupp.single x 1)
  apply finite_semidirect gaugeAction gen
  · intro P h n
    have hall : ∀ f : CX →₀ ℤ, Multiplicative.ofAdd f ∈ P := by
      intro f
      induction f using Finsupp.induction with
      | zero => exact P.one_mem
      | single_add x b f _ _ ih =>
        have hs : b • Finsupp.single x (1 : ℤ) = Finsupp.single x b := by
          rw [Finsupp.smul_single,zsmul_eq_mul,mul_one,Int.cast_id]
        rw [← hs]
        exact P.mul_mem (P.zpow_mem (h x) b) ih
    exact hall n.toAdd
  · refine ⟨1, fun _ => 0, fun x y _ => ?_⟩
    obtain ⟨g,hg⟩ := transitive x y
    refine ⟨g,?_⟩
    apply congrArg Multiplicative.ofAdd
    change Finsupp.domCongr (act g) (Finsupp.single x (1 : ℤ)) = Finsupp.single y 1
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,hg]

theorem actorsC_fg (d : ℕ) : Group.FG (ActorsC d) := by
  have hl : Group.FG Lamps := lamps_fg
  infer_instance

/-- A character invariant under reflection factors through the translation
lattice. On individual lamps, transitivity identifies reflected sites, while
reflection reverses the sign. -/
theorem actor_vanish (c : ActorsC d → ℝ) (h : ∀ g k, c (g*k) = c g + c k)
    (hf : ∀ g, c (flipAct g) = c g) (g : ActorsC d) : c g = c (1,g.2) := by
  let R (t : T) : ActorsC d := (SemidirectProduct.inr t,1)
  let L (b : CX →₀ ℤ) : ActorsC d := (SemidirectProduct.inl (Multiplicative.ofAdd b),1)
  have ho : c 1 = 0 := by
    have he := h 1 1
    rw [one_mul] at he
    linarith
  have hr (t : T) : c (R t) = 0 := by
    apply reflection_vanish (fun k => c (R k)) _ _ t
    · intro a b
      have H : R (a*b) = R a * R b := by simp only [R,Prod.mk_mul_mk,map_mul,one_mul]
      rw [H,h]
    · intro k
      have H : flipAct (R k) = R (reflect k) := by
        refine Prod.ext (SemidirectProduct.ext ?_ rfl) rfl
        change (Multiplicative.ofAdd (Finsupp.domCongr negC (0 : CX →₀ ℤ)))⁻¹ = 1
        rw [map_zero]
        exact inv_one
      rw [← H,hf]
  have hl (a b : CX →₀ ℤ) : L (a+b) = L a * L b := by
    change (SemidirectProduct.inl (Multiplicative.ofAdd a * Multiplicative.ofAdd b),1) = _
    simp only [L,Prod.mk_mul_mk,map_mul,one_mul]
  have hs (x : CX) (n : ℤ) : c (L (Finsupp.single x n)) = 0 := by
    obtain ⟨t,ht⟩ := transitive x (negC x)
    let a := Finsupp.single x n
    let b := Finsupp.single (negC x) n
    have he : L b = R t * L a * R t⁻¹ := by
      have hk : gaugeAction t (Multiplicative.ofAdd a) = Multiplicative.ofAdd b := by
        change Multiplicative.ofAdd (Finsupp.domCongr (act t) (Finsupp.single x n)) = _
        rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,ht]
      simp only [R,L,Prod.mk_mul_mk,one_mul,← SemidirectProduct.inl_aut,hk]
    have he' : flipAct (L a) = L (-b) := by
      refine Prod.ext (SemidirectProduct.ext ?_ (map_one reflect)) rfl
      change (Multiplicative.ofAdd (Finsupp.domCongr negC (Finsupp.single x n)))⁻¹ = _
      rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
      rfl
    have hc := congrArg c he
    rw [h,h,hr,hr] at hc
    have hd := hf (L a)
    rw [he'] at hd
    have hz := h (L (-b)) (L b)
    rw [← hl,neg_add_cancel,show L 0 = 1 by rfl,ho] at hz
    change c (L a) = 0
    linarith
  have hz (a : CX →₀ ℤ) : c (L a) = 0 := by
    induction a using Finsupp.induction with
    | zero => exact ho
    | single_add x n b _ _ ih => rw [hl,h,hs,ih,zero_add]
  have he : L g.1.left.toAdd * R g.1.right * (1,g.2) = g := by
    simp only [L,R,Prod.mk_mul_mk,one_mul,mul_one]
    exact Prod.ext (SemidirectProduct.inl_left_mul_inr_right g.1) rfl
  have hc := congrArg c he
  rw [h,h,hz,hr,zero_add,zero_add] at hc
  exact hc.symm

/-- An arrow in a dyadic chart with its choice of cut retained. -/
abbrev Vertex (d : ℕ) := CX × Arrow Points d

/-- Transport both endpoints using the cut-dependent order isomorphism.
Gauge values are read at the images of the two circle points. -/
def moveArrow (g : ActorsC d) (a : Vertex d) : Vertex d :=
  (act g.1.right a.1, {
    j := a.2.j
    x := localMap g.1.right a.1 a.2.x
    y := localMap g.1.right a.1 a.2.y
    c := a.2.c
    k := a.2.k + (g.1.left.toAdd (act g.1.right (point a.1 a.2.x)) -
      g.1.left.toAdd (act g.1.right (point a.1 a.2.y))) + pair (step a.2.c) g.2.toAdd
    ok := a.2.ok
    close h := a.2.close ((localMap g.1.right a.1).le_iff_le.mp h) })

theorem moveArrow_one (a : Vertex d) : moveArrow 1 a = a := by
  refine Prod.ext (act_one _) (Arrow.ext rfl (local_one _ _) (local_one _ _) rfl ?_)
  change a.2.k + ((0 : CX →₀ ℤ) _ - (0 : CX →₀ ℤ) _) + pair (step a.2.c) 0 = a.2.k
  simp [pair_zero]

theorem moveArrow_mul (g h : ActorsC d) (a : Vertex d) :
    moveArrow (g*h) a = moveArrow g (moveArrow h a) := by
  refine Prod.ext (act_mul _ _ _) (Arrow.ext rfl (local_mul _ _ _ _) (local_mul _ _ _ _) rfl ?_)
  have he : (g*h).1.right = g.1.right * h.1.right := rfl
  have hz : (g*h).2.toAdd = g.2.toAdd + h.2.toAdd := rfl
  simp only [moveArrow,he,hz,lamp_mul,act_mul,Equiv.symm_apply_apply,← act_point,
    pair,Pi.add_apply,mul_add,sum_add_distrib]
  ring

/-- The circle graph is a disjoint union of copies of the arrow graph,
with the cuts permuted by the actor group. -/
def circleGraph (d : ℕ) : GraphAction (ActorsC d) (Vertex d) where
  edge a b := a.1 = b.1 ∧ Adj a.2 b.2
  sym _ _ h := ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,h.2.2.2.2.symm⟩
  irr _ h := h.2.2.1 rfl
  act := moveArrow
  one := moveArrow_one
  mul := moveArrow_mul
  preserve g a b h := by
    rcases a with ⟨r,a⟩
    rcases b with ⟨s,b⟩
    obtain ⟨hrs,hj,hx,hy,hab⟩ := h
    change r = s at hrs
    subst s
    let e := localMap g.1.right r
    exact ⟨rfl,hj,(fun h' => hx (e.injective h')),(fun h' => hy (e.injective h')),
      hab.imp (fun h' => e.strictMono h') (fun h' => e.strictMono h')⟩

/-- Reflection reverses both the chart order and the arrow. -/
def reverseArrow (a : Vertex d) : Vertex d :=
  (negC a.1, {
    j := a.2.j
    x := rev a.2.y
    y := rev a.2.x
    c := a.2.c
    k := a.2.k
    ok := a.2.ok
    close h := a.2.close (le_of_not_gt fun h' => h.not_gt ((rev_lt_rev _ _).mpr h')) })

theorem reverse_edge {a b : Vertex d} (h : (circleGraph d).edge a b) :
    (circleGraph d).edge (reverseArrow a) (reverseArrow b) := by
  have hi : Injective rev := (show Involutive rev from rev_rev).injective
  exact ⟨congrArg negC h.1,h.2.1,fun e => h.2.2.2.1 (hi e),fun e => h.2.2.1 (hi e),
    h.2.2.2.2.imp (rev_lt_rev _ _).mpr (rev_lt_rev _ _).mpr⟩

theorem reverse_invol (a : Vertex d) : reverseArrow (reverseArrow a) = a :=
  Prod.ext (negC_negC _) (Arrow.ext rfl (rev_rev _) (rev_rev _) rfl rfl)

theorem reverse_act (g : ActorsC d) (a : Vertex d) :
    reverseArrow ((circleGraph d).act g a) = (circleGraph d).act (flipAct g) (reverseArrow a) := by
  refine Prod.ext (negC_act _ _) (Arrow.ext rfl (local_reflect _ _ _)
    (local_reflect _ _ _) rfl ?_)
  have hr : (flipAct g).1.right = reflect g.1.right := rfl
  have hz : (flipAct g).2 = g.2 := rfl
  simp only [circleGraph,reverseArrow,moveArrow,hr,hz,← negC_point,← negC_act,flip_lamp]
  ring

/-- A symmetry of the acting group together with a compatible graph symmetry. -/
structure SymmPair (L : GraphAction H V) where
  e : H → H
  p : V → V
  e_mul : ∀ g h, e (g*h) = e g * e h
  e_inv : Involutive e
  p_edge : ∀ a b, L.edge a b → L.edge (p a) (p b)
  p_inv : Involutive p
  equiv : ∀ g v, p (L.act g v) = L.act (e g) (p v)

namespace SymmPair

variable (L : GraphAction H V) (s : SymmPair L)

/-- Relabel generators by the graph symmetry. -/
def relabel : RAAG L →* RAAG L :=
  PresentedGroup.toGroup (f := fun v => letter L (s.p v)) (by
    rintro r ⟨a,b,h,rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact commute_letter L (s.p_edge a b h))

theorem relabel_letter (v : V) : relabel L s (letter L v) = letter L (s.p v) :=
  PresentedGroup.toGroup.of _

/-- Invert each individual generator while preserving the order of a word. -/
def reverseLetters : RAAG L →* RAAG L :=
  PresentedGroup.toGroup (f := fun v => (letter L v)⁻¹) (by
    rintro r ⟨a,b,h,rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have hc : Commute (letter L a) (letter L b) :=
      mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (commute_letter L h))
    rw [hc.inv_left.inv_right.mul_inv_cancel, mul_inv_cancel])

theorem reverse_letter (v : V) : reverseLetters L (letter L v) = (letter L v)⁻¹ :=
  PresentedGroup.toGroup.of _

/-- Compatible involutions on the factors give an automorphism of the product. -/
def liftPair (f : RAAG L →* RAAG L) (e : H → H)
    (hf : f.comp f = MonoidHom.id _) (he : Involutive e)
    (hm : ∀ g h, e (g*h) = e g * e h)
    (ht : ∀ g, f.comp (permute L g) = (permute L (e g)).comp f) :
    MulAut (ProductGroup L) where
  toFun g := ⟨f g.left, e g.right⟩
  invFun g := ⟨f g.left, e g.right⟩
  left_inv g := SemidirectProduct.ext (DFunLike.congr_fun hf g.left) (he g.right)
  right_inv g := SemidirectProduct.ext (DFunLike.congr_fun hf g.left) (he g.right)
  map_mul' g h := by
    refine SemidirectProduct.ext ?_ (hm _ _)
    change f (g.left * permute L g.right h.left) =
      f g.left * permute L (e g.right) (f h.left)
    rw [map_mul]
    exact congrArg (f g.left * ·) (DFunLike.congr_fun (ht g.right) h.left)

def alpha : MulAut (ProductGroup L) :=
  liftPair L (relabel L s) s.e (by
    apply PresentedGroup.ext
    intro v
    change relabel L s (relabel L s (letter L v)) = letter L v
    rw [relabel_letter, relabel_letter, s.p_inv v]) s.e_inv s.e_mul (by
      intro g
      apply PresentedGroup.ext
      intro v
      change relabel L s (permute L g (letter L v)) =
        permute L (s.e g) (relabel L s (letter L v))
      rw [perm_letter, relabel_letter, relabel_letter, perm_letter, s.equiv])

def beta : MulAut (ProductGroup L) :=
  liftPair L (reverseLetters L) id (by
    apply PresentedGroup.ext
    intro v
    change reverseLetters L (reverseLetters L (letter L v)) = letter L v
    rw [reverse_letter, map_inv, reverse_letter, inv_inv]) (fun _ => rfl)
    (fun _ _ => rfl) (by
      intro g
      apply PresentedGroup.ext
      intro v
      change reverseLetters L (permute L g (letter L v)) =
        permute L g (reverseLetters L (letter L v))
      rw [perm_letter, reverse_letter, reverse_letter, map_inv, perm_letter])

private theorem alpha_sq : alpha L s * alpha L s = 1 :=
  MulEquiv.ext fun g => (alpha L s).left_inv g

private theorem beta_sq : beta L * beta L = 1 :=
  MulEquiv.ext fun g => (beta L).left_inv g

private theorem beta_alpha : Commute (beta L) (alpha L s) := by
  have he : (reverseLetters L).comp (relabel L s) =
      (relabel L s).comp (reverseLetters L) := by
    apply PresentedGroup.ext
    intro v
    change reverseLetters L (relabel L s (letter L v)) =
      relabel L s (reverseLetters L (letter L v))
    rw [relabel_letter, reverse_letter, reverse_letter, map_inv, relabel_letter]
  exact MulEquiv.ext fun g => SemidirectProduct.ext (DFunLike.congr_fun he g.left) rfl

private theorem bit_add {G : Type} [Group G] (g : G) (hg : g * g = 1)
    (a b : ZMod 2) :
    (if a+b = 1 then g else 1) =
      (if a = 1 then g else 1) * (if b = 1 then g else 1) := by
  have hn : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases hn a with rfl | rfl <;> rcases hn b with rfl | rfl <;>
    simp [hg, show (1 : ZMod 2)+1 = 0 by decide]

end SymmPair

section PairAction

open SymmPair SemidirectProduct

variable (L : GraphAction H V) (s : SymmPair L)

/-- The two bits of the holonomy act by the commuting involutions of
relabeling and inverting individual letters. -/
def pairAction : HQ →* MulAut (ProductGroup L) where
  toFun x := (if x.toAdd.1 = 1 then alpha L s else 1) *
             (if x.toAdd.2 = 1 then beta L else 1)
  map_one' := by
    change (if (0 : ZMod 2) = 1 then alpha L s else 1) *
      (if (0 : ZMod 2) = 1 then beta L else 1) = 1
    simp
  map_mul' x y := by
    change (if x.toAdd.1+y.toAdd.1 = 1 then alpha L s else 1) *
      (if x.toAdd.2+y.toAdd.2 = 1 then beta L else 1) = _
    rw [bit_add _ (alpha_sq L s), bit_add _ (beta_sq L)]
    have hc : Commute (if y.toAdd.1 = 1 then alpha L s else 1)
        (if x.toAdd.2 = 1 then beta L else 1) := by
      split_ifs
      · exact (beta_alpha L s).symm
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_left _
    exact hc.mul_mul_mul_comm _ _

theorem pairAction_A_inr (g : H) :
    pairAction L s hA (inr g) = inr (s.e g) := by
  change ((if (1 : ZMod 2) = 1 then alpha L s else 1) *
    (if (0 : ZMod 2) = 1 then beta L else 1)) (inr g) = inr (s.e g)
  simp only [ite_true, zero_ne_one, ite_false, mul_one]
  exact SemidirectProduct.ext (map_one (relabel L s)) rfl

theorem pairAction_B_letter (v : V) :
    pairAction L s hB (inl (letter L v)) = (inl (letter L v))⁻¹ := by
  change ((if (0 : ZMod 2) = 1 then alpha L s else 1) *
    (if (1 : ZMod 2) = 1 then beta L else 1)) (inl (letter L v)) = _
  simp only [ite_true, zero_ne_one, ite_false, one_mul]
  rw [← map_inv]
  exact SemidirectProduct.ext (reverse_letter L v) rfl

theorem pairAction_right (x : HQ) (g : ProductGroup L) :
    (pairAction L s x g).right = if x.toAdd.1 = 1 then s.e g.right else g.right := by
  change (((if x.toAdd.1 = 1 then alpha L s else 1) *
    (if x.toAdd.2 = 1 then beta L else 1)) g).right = _
  split_ifs <;> rfl

end PairAction

open Resolution SemidirectProduct in
/-- A character killing the second factor retains degree-one homological
Sigma membership when passing to a semidirect product with a finitely
generated group. Cayley paths first reach the left factor, then move
by the right factor at constant height. -/
theorem sigma_one_semidirect {J K : Type} [Group J] [Group K] [Group.FG K]
    (φ : K →* MulAut J) (ψ : J ⋊[φ] K → ℝ) (h : RealCharacter _ ψ)
    (hz : ∀ k, ψ (SemidirectProduct.inr k) = 0) (R : Type) [CommRing R] [Nontrivial R]
    (hf : HomSigma J R (fun g => ψ (SemidirectProduct.inl g)) 1) :
    HomSigma _ R ψ 1 := by
  obtain ⟨hχ,hfp⟩ := hf
  let L := nonnegative (fun g : J => ψ (SemidirectProduct.inl g)) hχ
  let M := nonnegative ψ h
  let u : L →* M := {
    toFun := fun x => ⟨SemidirectProduct.inl x.val,x.property⟩
    map_one' := Subtype.ext (map_one SemidirectProduct.inl)
    map_mul' := fun x y => Subtype.ext (map_mul SemidirectProduct.inl x.val y.val) }
  let v : K →* M := {
    toFun := fun k => ⟨SemidirectProduct.inr k, (hz k).ge⟩
    map_one' := Subtype.ext (map_one SemidirectProduct.inr)
    map_mul' := fun x y => Subtype.ext (map_mul SemidirectProduct.inr x y) }
  obtain ⟨S,hS,cS⟩ := cayley_of_fp_one L R hfp
  obtain ⟨B,hB,cB⟩ := cayley_of_fp_one K R (fp_one_of_fg K R)
  refine ⟨h,fp_one_of_cayley M R (u '' S ∪ v '' B) ((hS.image u).union (hB.image v)) ?_⟩
  intro P h1 hstep x
  have left (a : L) : P (u a) := by
    apply cS (fun b => P (u b)) (by rw [map_one]; exact h1) _ a
    intro b s hs
    rw [map_mul]
    exact hstep _ _ (Set.mem_union_left _ (Set.mem_image_of_mem u hs))
  have prod (a : L) (k : K) : P (u a * v k) := by
    apply cB (fun t => P (u a * v t)) (by rw [map_one,mul_one];exact left a) _ k
    intro b s hs
    rw [map_mul,←mul_assoc]
    exact hstep _ _ (Set.mem_union_right _ (Set.mem_image_of_mem v hs))
  have hx : 0 ≤ ψ (SemidirectProduct.inl x.val.left) := by
    have e := h.1 (SemidirectProduct.inl x.val.left) (SemidirectProduct.inr x.val.right)
    rw [inl_left_mul_inr_right, hz, add_zero] at e
    rw [← e]
    exact x.property
  let a : L := ⟨x.val.left,hx⟩
  have he : u a * v x.val.right = x := Subtype.ext (inl_left_mul_inr_right x.val)
  exact he ▸ prod a x.val.right

def symmetry (d : ℕ) : SymmPair (circleGraph d) where
  e := flipAct
  p := reverseArrow
  e_mul := flipAct_mul
  e_inv := flipAct_flipAct
  p_edge _ _ := reverse_edge
  p_inv := reverse_invol
  equiv := reverse_act

abbrev P (d : ℕ) := ProductGroup (circleGraph d)

def holAction (d : ℕ) : Q →* MulAut (P d) := (pairAction (circleGraph d) (symmetry d)).comp hol

/-- The torsion-free extension with all cuts, both involutions and the lattice. -/
abbrev G (d : ℕ) := P d ⋊[holAction d] Q

theorem holAction_lattice (q : Q) (g : P d) : (holAction d q g).right.2 = g.right.2 := by
  unfold holAction
  rw [MonoidHom.comp_apply, pairAction_right]
  split <;> rfl

def project (d : ℕ) : G d →* Multiplicative (Vec d) where
  toFun g := g.left.right.2
  map_one' := rfl
  map_mul' g h := congrArg (g.left.right.2 * ·) (holAction_lattice g.right h.left)

open SemidirectProduct in
def embed (d : ℕ) : Multiplicative (Vec d) →* G d :=
  inl.comp (inr.comp (MonoidHom.inr _ _))

theorem split_project (z : Multiplicative (Vec d)) : project d (embed d z) = z := rfl
theorem lift_torsion_free (g : T) (k : ℕ) (hk : 0 < k)
    (h : g ^ k = 1) : g = 1 := by
  apply Subtype.ext
  apply OrderIso.ext
  funext x
  change g.val x = x
  rcases lt_trichotomy (g.val x) x with hx | hx | hx
  · have hanti : StrictAnti (fun i : ℕ => (g ^ i).val x) := by
      apply strictAnti_nat_of_succ_lt
      intro i
      rw [pow_succ]
      exact (g ^ i).val.strictMono hx
    have he := hanti hk
    simp only [pow_zero, h] at he
    exact (lt_irrefl _ he).elim
  · exact hx
  · have hmono : StrictMono (fun i : ℕ => (g ^ i).val x) := by
      apply strictMono_nat_of_lt_succ
      intro i
      rw [pow_succ]
      exact (g ^ i).val.strictMono hx
    have he := hmono hk
    simp only [pow_zero, h] at he
    exact (lt_irrefl _ he).elim

theorem G_torsion_free (g : G d) (k : ℕ) (hk : 0 < k) (h : g^k = 1) : g = 1 := by
  refine semidirect_torsion_free g k ?_ (fun a => Q_torsion a k hk) h
  intro p
  refine semidirect_torsion_free p k (fun a => raag_torsion_free _ a k hk) ?_
  intro a ha
  refine Prod.ext (semidirect_torsion_free a.1 k (fun _ => (pow_eq_one_iff_left hk.ne').mp)
    (fun t => lift_torsion_free t k hk) ?_) ((pow_eq_one_iff_left hk.ne').mp ?_)
  · change (MonoidHom.fst _ _ a)^k = 1
    rw [← map_pow, ha, map_one]
  · change (MonoidHom.snd _ _ a)^k = 1
    rw [← map_pow, ha, map_one]

open SemidirectProduct in
/-- The Q component has no characters. Conjugation by the second screw
motion kills every Artin exponent, while the first gives precisely the
reflection relation on the acting group. -/
theorem factor_project (χ : G d → ℝ) (h : ∀ g k, χ (g*k) = χ g + χ k)
    (g : G d) : χ g = χ (embed d (project d g)) := by
  have hq : ∀ q : Q, χ (inr q) = 0 :=
    Q_vanish (fun q => χ (inr q)) (fun a b => by rw [map_mul,h])
  let c (p : P d) := χ (inl p)
  have hc (a b : P d) : c (a*b) = c a + c b := by unfold c; rw [map_mul,h]
  have hinv (q : Q) (p : P d) : c (holAction d q p) = c p := by
    unfold c
    rw [inl_aut,h,h,hq,hq,zero_add,add_zero]
  have hz : c 1 = 0 := by have he := hc 1 1; rw [one_mul] at he; linarith
  let a : RAAG (circleGraph d) →* Multiplicative ℝ :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (c (inl x))) (by
      intro x y
      rw [map_mul,hc]
      rfl)
  have ha : a = 1 := by
    apply PresentedGroup.ext
    intro v
    change Multiplicative.ofAdd (c (inl (letter (circleGraph d) v))) = 1
    have hb := hinv screwB (inl (letter (circleGraph d) v))
    rw [holAction,MonoidHom.comp_apply,hol_screwB,pairAction_B_letter] at hb
    have he := hc (inl (letter (circleGraph d) v))⁻¹ (inl (letter (circleGraph d) v))
    rw [inv_mul_cancel,hz,hb] at he
    exact Multiplicative.toAdd.injective (show c (inl (letter (circleGraph d) v)) = 0 by linarith)
  have van (x : RAAG (circleGraph d)) : c (inl x) = 0 :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun ha x)
  have hα (u : ActorsC d) : c (inr (flipAct u)) = c (inr u) := by
    have hu := hinv screwA (inr u)
    rw [holAction,MonoidHom.comp_apply,hol_screwA,pairAction_A_inr] at hu
    exact hu
  calc
    χ g = χ (inl g.left * inr g.right) := by rw [inl_left_mul_inr_right]
    _ = c g.left := by rw [h,hq,add_zero]
    _ = c (inl g.left.left * inr g.left.right) := by rw [inl_left_mul_inr_right]
    _ = c (inr g.left.right) := by rw [hc,van,zero_add]
    _ = _ := actor_vanish (fun u => c (inr u)) (fun x y => by rw [map_mul,hc]) hα g.left.right

def pull (w : Fin d → ℝ) (g : G d) : ℝ := evalR w (project d g).toAdd

theorem pull_step (w : Fin d → ℝ) (i : Fin d) :
    pull w (embed d (Multiplicative.ofAdd (step (i,false)))) = w i := by
  simp [pull,split_project,evalR,step,mul_ite]

theorem pull_real (w : Fin d → ℝ) (hw : w ≠ 0) : RealCharacter _ (pull w) := by
  constructor
  · intro a b
    simp [pull,evalR,toAdd_mul,mul_add,sum_add_distrib]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    exact ⟨_,(pull_step w i).trans_ne hi⟩

theorem character_coordinates (χ : G d → ℝ) (h : ∀ g k, χ (g*k) = χ g + χ k) :
    ∃! w : Fin d → ℝ, χ = pull w := by
  let f : Vec d →+ ℝ := AddMonoidHom.mk' (fun z => χ (embed d (Multiplicative.ofAdd z)))
    (by intro x y; rw [ofAdd_add,map_mul,h])
  let w (i : Fin d) := f (step (i,false))
  refine ⟨w,?_,?_⟩
  · funext g
    let z := (project d g).toAdd
    have he : ∑ i : Fin d, z i • step (i,false) = z := by
      funext j
      simp [Finset.sum_apply,step,mul_ite]
    calc
      _ = f z := factor_project χ h g
      _ = f (∑ i : Fin d, z i • step (i,false)) := congrArg f he.symm
      _ = pull w g := by
        rw [map_sum]
        apply sum_congr rfl
        intro i _
        rw [map_zsmul,zsmul_eq_mul,mul_comm]
  · intro v hv
    funext i
    exact (pull_step v i).symm.trans (congrFun hv.symm _)

/-- All real characters factor uniquely through the integral lattice,
including the zero character. -/
theorem full_character (χ : G d → ℝ) (h : ∀ g k, χ (g*k) = χ g + χ k) :
    ∃! f : Vec d →+ ℝ, ∀ g, χ g = f (project d g).toAdd := by
  let f : Vec d →+ ℝ := AddMonoidHom.mk' (fun z => χ (embed d (Multiplicative.ofAdd z)))
    (by intro x y; rw [ofAdd_add,map_mul,h])
  refine ⟨f,factor_project χ h,?_⟩
  intro u hu
  apply AddMonoidHom.ext
  intro x
  exact (hu (embed d (Multiplicative.ofAdd x))).symm

theorem pull_iff (w : Fin d → ℝ) : RealCharacter _ (pull w) ↔ w ≠ 0 := by
  refine ⟨fun h he => ?_,pull_real w⟩
  obtain ⟨x,hx⟩ := h.2
  simp [he,pull,evalR] at hx

theorem character_sphere (χ : G d → ℝ) :
    RealCharacter _ χ ↔ ∃! w : Fin d → ℝ, w ≠ 0 ∧ χ = pull w := by
  constructor
  · intro hc
    obtain ⟨w,rfl,hu⟩ := character_coordinates χ hc.1
    exact ⟨w,⟨(pull_iff w).mp hc,rfl⟩,fun v hv => hu v hv.2⟩
  · rintro ⟨w,⟨hw,rfl⟩,_⟩
    exact pull_real w hw

/-- The extension by the affine group, acting through the two holonomy bits. -/
abbrev Extension (L : GraphAction H V) (s : SymmPair L) :=
  ProductGroup L ⋊[(pairAction L s).comp hol] Q

/-- The translation kernel acts trivially on all vertices. -/
def expanded (L : GraphAction H V) : GraphAction (H × hol.ker) V where
  edge := L.edge
  sym := L.sym
  irr := L.irr
  act g := L.act g.1
  one := L.one
  mul g h := L.mul g.1 h.1
  preserve g := L.preserve g.1

section ExtensionIndex

open SemidirectProduct

variable (L : GraphAction H V) (s : SymmPair L)

/-- Isolate the new direct factor in the expanded graph action. -/
def expandedEquiv : ProductGroup (expanded L) ≃* ProductGroup L × hol.ker where
  toFun g := (⟨g.left,g.right.1⟩,g.right.2)
  invFun g := ⟨g.1.left,g.1.right,g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Inclusion of the expanded graph product over the translation kernel. -/
def includeExpanded : ProductGroup (expanded L) →* Extension L s where
  toFun g := ⟨⟨g.left,g.right.1⟩,g.right.2.val⟩
  map_one' := rfl
  map_mul' g h := by
    refine SemidirectProduct.ext ?_ rfl
    change (expandedEquiv L g).1 * (expandedEquiv L h).1 =
      (expandedEquiv L g).1 * pairAction L s (hol g.right.2.val) (expandedEquiv L h).1
    rw [MonoidHom.mem_ker.mp g.right.2.property, map_one, MulAut.one_apply]

/-- Holonomy projection on the full extension. -/
def extensionHol : Extension L s →* HQ := hol.comp rightHom

theorem extensionHol_onto : Surjective (extensionHol L s) := by
  intro x
  obtain ⟨a,ha⟩ := hol_onto x
  exact ⟨inr a,ha⟩

theorem extensionHol_includeExpanded (g : ProductGroup (expanded L)) :
    extensionHol L s (includeExpanded L s g) = 1 :=
  MonoidHom.mem_ker.mp g.right.2.property

theorem includeExpanded_injective : Injective (includeExpanded L s) := by
  intro g h he
  have h₁ : (expandedEquiv L g).1 = (expandedEquiv L h).1 :=
    congrArg (fun z : Extension L s => z.left) he
  have h₂ : (expandedEquiv L g).2 = (expandedEquiv L h).2 :=
    Subtype.ext (congrArg (fun z : Extension L s => z.right) he)
  exact (expandedEquiv L).injective (Prod.ext h₁ h₂)

theorem includeExpanded_range : (includeExpanded L s).range = (extensionHol L s).ker := by
  apply SetLike.ext
  intro g
  constructor
  · rintro ⟨z,rfl⟩
    exact extensionHol_includeExpanded L s z
  · intro hg
    exact ⟨⟨g.left.left, g.left.right, ⟨g.right,hg⟩⟩,rfl⟩

/-- The holonomy kernel is the direct product of the original graph
semidirect product with the translation subgroup. -/
def extensionKerEquiv : (extensionHol L s).ker ≃* ProductGroup L × hol.ker where
  toFun g := (g.val.left, ⟨g.val.right,g.property⟩)
  invFun g := ⟨⟨g.1,g.2.val⟩,g.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := by
    refine Prod.ext ?_ rfl
    have hg : hol g.val.right = 1 := g.property
    change g.val.left * pairAction L s (hol g.val.right) h.val.left = g.val.left * h.val.left
    rw [hg,map_one,MulAut.one_apply]

theorem includeExpanded_index : (includeExpanded L s).range.index = 4 := by
  rw [includeExpanded_range, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (extensionHol_onto L s),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]

/-- The four right cosets have representatives inside the affine factor. -/
theorem includeExpanded_transversal :
    ∃ r : HQ → Q, (∀ x, hol (r x) = x) ∧
      Bijective (fun p : ProductGroup (expanded L) × HQ =>
        includeExpanded L s p.1 * inr (r p.2)) := by
  let r := surjInv hol_onto
  have hr (x : HQ) : hol (r x) = x := surjInv_eq hol_onto x
  have he (x : HQ) : extensionHol L s (inr (r x)) = x := hr x
  refine ⟨r,hr,?_,?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ h
    change includeExpanded L s a * inr (r x) = includeExpanded L s b * inr (r y) at h
    have hxy := congrArg (extensionHol L s) h
    simp only [map_mul, extensionHol_includeExpanded, he, one_mul] at hxy
    subst y
    exact Prod.ext (includeExpanded_injective L s (mul_right_cancel h)) rfl
  · intro g
    let x := extensionHol L s g
    have hk : g * (inr (r x))⁻¹ ∈ (includeExpanded L s).range := by
      rw [includeExpanded_range, MonoidHom.mem_ker, map_mul, map_inv, he]
      exact mul_inv_cancel _
    obtain ⟨a,ha⟩ := hk
    refine ⟨(a,x),?_⟩
    change includeExpanded L s a * inr (r x) = g
    rw [ha, inv_mul_cancel_right]

end ExtensionIndex

open Resolution
section Restriction
variable {J K I : Type} [Monoid J] [Monoid K] [Fintype I]
    (ι : J →* K) (r : I → K) (he : Bijective (fun p : J × I => ι p.1 * r p.2))
    {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {ρ : K → M →ₗ[R] M} {σ : J → N →ₗ[R] N}

include he

/-- A free K-module remains free of finite rank over J when K is the
disjoint union of finitely many regular left J-sets. -/
private theorem restrictFree (R : Type) [CommRing R] (k : ℕ) :
    ∃ e : Free J R (Fintype.card (I × Fin k)) ≃ₗ[R] Free K R k,
      ∀ g x, e (Resolution.act g x) = Resolution.act (ι g) (e x) := by
  let d := (Fintype.equivFin (I × Fin k)).symm
  let a : J × Fin (Fintype.card (I × Fin k)) ≃ K × Fin k :=
    ((Equiv.prodCongr (Equiv.refl J) d).trans (Equiv.prodAssoc J I (Fin k)).symm).trans
      (Equiv.prodCongr (Equiv.ofBijective _ he) (Equiv.refl (Fin k)))
  refine ⟨Finsupp.domLCongr a,?_⟩
  intro g x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]
  | single i b =>
    obtain ⟨j,s⟩ := i
    rw [Resolution.act,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      Finsupp.domLCongr_single,Finsupp.domLCongr_single,Resolution.act,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    change Finsupp.single (ι (g*j) * r (d s).1,(d s).2) b =
      Finsupp.single (ι g * (ι j * r (d s).1),(d s).2) b
    rw [map_mul,mul_assoc]

/-- Transport a free cover and the restricted action on its kernel together. -/
private theorem restrictCover (p : Cover ρ) (u : N ≃ₗ[R] M)
    (hu : ∀ g x, u (σ g x) = ρ (ι g) (u x)) :
    ∃ q : Cover σ, ∃ v : q.proj.ker ≃ₗ[R] p.proj.ker,
      ∀ g x, v (kerAct q g x) = kerAct p (ι g) (v x) := by
  obtain ⟨e,ha⟩ := restrictFree ι r he R p.rank
  let q : Cover σ :=
    { rank := Fintype.card (I × Fin p.rank)
      proj := u.symm.toLinearMap.comp (p.proj.comp e.toLinearMap)
      onto := by
        intro y
        obtain ⟨x,hx⟩ := p.onto (u y)
        refine ⟨e.symm x, ?_⟩
        change u.symm (p.proj (e (e.symm x))) = y
        rw [e.apply_symm_apply,hx,u.symm_apply_apply]
      equiv := by
        intro g x
        change u.symm (p.proj (e (Resolution.act g x))) = σ g (u.symm (p.proj (e x)))
        rw [u.symm_apply_eq,hu,u.apply_symm_apply,ha,p.equiv] }
  have hker : q.proj.ker.map e.toLinearMap = p.proj.ker := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext y
    rw [Submodule.mem_comap,LinearMap.mem_ker,LinearMap.mem_ker]
    change u.symm (p.proj (e (e.symm y))) = 0 ↔ _
    rw [e.apply_symm_apply,u.symm.map_eq_zero_iff]
  refine ⟨q,e.ofSubmodules _ _ hker,?_⟩
  intro g x
  exact Subtype.ext (ha g x.val)

private theorem restrictRes {n : ℕ} (h : finiteRes K R n M ρ) (u : N ≃ₗ[R] M)
    (hu : ∀ g x, u (σ g x) = ρ (ι g) (u x)) : finiteRes J R n N σ := by
  induction n generalizing M N with
  | zero =>
    obtain ⟨p⟩ := h
    obtain ⟨q,_⟩ := restrictCover ι r he p u hu
    exact ⟨q⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,v,hv⟩ := restrictCover ι r he p u hu
    exact ⟨q,ih hp v hv⟩

/-- Type FP descends along a monoid homomorphism admitting a finite transversal
with unique expressions ι(j) r(i). -/
theorem typeFP_restrict {n : ℕ} (h : TypeFP K R n) : TypeFP J R n :=
  restrictRes ι r he h (LinearEquiv.refl R R) (fun _ _ => rfl)

end Restriction

/-- Changing the monoid by an isomorphism preserves all finite-resolution degrees. -/
theorem typeFP_equiv {J K : Type} [Monoid J] [Monoid K] (e : J ≃* K)
    {R : Type} [CommRing R] {n : ℕ} : TypeFP J R n ↔ TypeFP K R n := by
  have aux {A B : Type} [Monoid A] [Monoid B] (f : A ≃* B) :
      TypeFP B R n → TypeFP A R n := by
    apply typeFP_restrict f.toMonoidHom (fun _ : Unit => 1)
    change Bijective (fun p : A × Unit => f p.1 * 1)
    simp only [mul_one]
    exact (Equiv.prodUnique A Unit |>.trans f.toEquiv).bijective
  exact ⟨aux e.symm,aux e⟩

section RestrictionCharacter
variable {J K I : Type} [Group J] [Group K] [Fintype I]
    (ι : J →* K) (r : I → K) (he : Bijective (fun p : J × I => ι p.1 * r p.2))
    {R : Type} [CommRing R] {n : ℕ}
include he

/-- A transversal of height zero also restricts the nonnegative monoids. -/
theorem typeFP_restrict_positive (χ : K →* Multiplicative ℤ) (hz : ∀ i, χ (r i) = 1)
    (h : TypeFP (positive χ) R n) : TypeFP (positive (χ.comp ι)) R n := by
  let j : positive (χ.comp ι) →* positive χ :=
    { toFun := fun x => ⟨ι x.val,x.property⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun x y => Subtype.ext (map_mul ι x.val y.val) }
  let s : I → positive χ := fun i => ⟨r i, by
    change 0 ≤ (χ (r i)).toAdd
    rw [hz,toAdd_one]⟩
  refine typeFP_restrict j s ⟨?_,?_⟩ h
  · rintro ⟨x,i⟩ ⟨y,k⟩ hxy
    have e : (x.val,i) = (y.val,k) := he.1 (congrArg Subtype.val hxy)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.mk.inj e).2
  · intro x
    obtain ⟨⟨y,i⟩,hy⟩ := he.2 x.val
    change ι y * r i = x.val at hy
    have hx : 0 ≤ (χ x.val).toAdd := x.property
    rw [← hy,map_mul,hz,mul_one] at hx
    exact ⟨(⟨y,hx⟩,i),Subtype.ext hy⟩

/-- A transversal inside a kernel also restricts the kernel resolution. -/
theorem typeFP_restrict_kernel {T : Type} [Group T] (χ : K →* T) (hz : ∀ i, χ (r i) = 1)
    (h : TypeFP χ.ker R n) : TypeFP (χ.comp ι).ker R n := by
  let j : (χ.comp ι).ker →* χ.ker :=
    { toFun := fun x => ⟨ι x.val,x.property⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun x y => Subtype.ext (map_mul ι x.val y.val) }
  let s : I → χ.ker := fun i => ⟨r i,MonoidHom.mem_ker.mpr (hz i)⟩
  refine typeFP_restrict j s ⟨?_,?_⟩ h
  · rintro ⟨x,i⟩ ⟨y,k⟩ hxy
    have e : (x.val,i) = (y.val,k) := he.1 (congrArg Subtype.val hxy)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.mk.inj e).2
  · intro x
    obtain ⟨⟨y,i⟩,hy⟩ := he.2 x.val
    change ι y * r i = x.val at hy
    have hx : χ x.val = 1 := MonoidHom.mem_ker.mp x.property
    rw [← hy,map_mul,hz,mul_one] at hx
    exact ⟨(⟨y,hx⟩,i),Subtype.ext hy⟩

end RestrictionCharacter

/-- A strict order inside each chart, following the tails of the arrows. -/
def tailBefore (x y : Vertex d) : Prop := x.1 = y.1 ∧ x.2.x < y.2.x

theorem tail_asymm (x y : Vertex d) (h : tailBefore x y) : ¬ tailBefore y x :=
  fun he => h.2.not_gt he.2

theorem tail_preserved (g : ActorsC d) (x y : Vertex d) (h : tailBefore x y) :
    tailBefore (moveArrow g x) (moveArrow g y) := by
  rcases x with ⟨r,x⟩
  rcases y with ⟨s,y⟩
  obtain ⟨e,lt⟩ := h
  change r = s at e
  subst s
  exact ⟨rfl,(localMap g.1.right r).strictMono lt⟩

/-- A closed cycle in one chart. The loop of length one is allowed. -/
def cutClique (r : CX) (p : Pattern Points d n) : Cliques (circleGraph d) n :=
  ⟨fun i => (r,arrowAt (p,0) i),fun i k hi => ⟨rfl,(listClique DyadicAction.action (p,0)).property i k hi⟩⟩

private theorem cut_stabilizer (r : CX) (p : Pattern Points d n)
    (hc : ClosedEdges p.x p.y univ) (g : ActorsC d)
    (h : ∀ i, moveArrow g ((cutClique r p).val i) = (cutClique r p).val i) :
    pair (signature p.c univ) g.2.toAdd = 0 := by
  let u (x : Points) := g.1.left.toAdd (act g.1.right (point r x))
  have hk (i : Fin n) : 0 + (u (p.x i) - u (p.y i)) +
      pair (step (p.c i)) g.2.toAdd = 0 :=
    congrArg (fun a : Vertex d => a.2.k) (h i)
  have ht := sum_congr (s₁:=univ) rfl (fun i _ => hk i)
  rw [sum_add_distrib,sum_add_distrib,← pairSum,telescope p.tails p.heads hc u] at ht
  simpa using ht

/-- A sorted clique at the required weight, whose pointwise stabilizer
annihilates the chosen covector. -/
theorem circle_clique (v : Vec d) (j : Fin d) (hj : v j ≠ 0) (hw : weight v = n) :
    ∃ a : Cliques (circleGraph d) n, (∀ i k, i < k → tailBefore (a.val i) (a.val k)) ∧
      ∀ g : ActorsC d, (∀ i, moveArrow g (a.val i) = a.val i) → pair v g.2.toAdd = 0 := by
  let : Infinite Points := infinite_points
  have hn : 0 < weight v :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,Int.natAbs_pos.mpr hj⟩
  rw [hw] at hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have aux (w : Vec d) (hwj : 0 < w j) (hwm : weight w = m+1)
      (hz : ∀ z, pair w z = 0 → pair v z = 0) :
      ∃ a : Cliques (circleGraph d) (m+1), (∀ i k, i < k → tailBefore (a.val i) (a.val k)) ∧
        ∀ g : ActorsC d, (∀ i, moveArrow g (a.val i) = a.val i) → pair v g.2.toAdd = 0 := by
    obtain ⟨p,hp,hs,ht⟩ := Bar.cycleSorted Points w j hwj hwm
    refine ⟨cutClique (pt 0) p,fun _ _ h => ⟨rfl,ht h⟩,fun g hg => hz _ ?_⟩
    rw [← hs]
    exact cut_stabilizer _ p hp g hg
  rcases lt_or_gt_of_ne hj with h|h
  · refine aux (-v) (by simpa) (by simpa [weight] using hw) ?_
    intro z hz
    simpa [pair,Finset.sum_neg_distrib] using hz
  · exact aux v h hw (fun _ h => h)

section CircleObstruction
open Resolution

variable (L : GraphAction H (Vertex d)) (φ : H →* ActorsC d)
    (he : ∀ a b, (circleGraph d).edge a b → L.edge a b)
    (ha : ∀ g a, L.act g a = moveArrow (φ g) a)
    (χ : H →* Multiplicative ℤ) (onto : Surjective χ)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : v ≠ 0)
    (hk : ∀ g, pair v (φ g).2.toAdd = 0 → χ g = 1)

include he ha hv hk in
private theorem circle_test :
    weight v ≠ 0 ∧ (∀ g, ∀ x y, tailBefore x y → tailBefore (L.act g x) (L.act g y)) ∧
    ∃ a : Cliques L (weight v), (∀ i j, i < j → tailBefore (a.val i) (a.val j)) ∧
      ∀ g, (∀ i, L.act g (a.val i) = a.val i) → χ g = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  obtain ⟨a,hs,hf⟩ := circle_clique v j hj rfl
  refine ⟨(show 0 < weight v from
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,Int.natAbs_pos.mpr hj⟩).ne',?_,
    ⟨a.val,fun i j h => he _ _ (a.property i j h)⟩,hs,?_⟩
  · intro g x y h
    rw [ha,ha]
    exact tail_preserved _ _ _ h
  · intro g hg
    exact hk g (hf _ (fun i => (ha _ _).symm.trans (hg i)))

include he ha onto hv hk

/-- The obstruction persists when the acting group has a factor
acting trivially, and for every character killed by the same stabilizer. -/
theorem circle_not_fp :
    ¬ TypeFP (positive (χ.comp (SemidirectProduct.rightHom : ProductGroup L →* H))) R (weight v) := by
  obtain ⟨hn,hr,a,hs,hfix⟩ := circle_test L φ he ha χ v hv hk
  exact graph_not_fp L χ onto R hn tailBefore tail_asymm hr a hs hfix

omit [Nontrivial R] in
/-- Lifts of distinct integer heights put a fixed sorted clique into
different kernel orbits, supplying independent cohomology classes. -/
theorem circle_kernel_classes :
    Bar.IndependentClasses (χ.comp (SemidirectProduct.rightHom : ProductGroup L →* H)).ker
      R (weight v) := by
  obtain ⟨hn,hr,a,hs,hfix⟩ := circle_test L φ he ha χ v hv hk
  let lift (i : ℕ) : H := (onto (Multiplicative.ofAdd (i : ℤ))).choose
  have hl (i : ℕ) : (χ (lift i)).toAdd = (i : ℤ) :=
    congrArg Multiplicative.toAdd (onto (Multiplicative.ofAdd (i : ℤ))).choose_spec
  let vs (i : ℕ) : Cliques L (weight v) :=
    ⟨fun k => L.act (lift i) (a.val k),fun k j e => L.preserve _ _ _ (a.property k j e)⟩
  refine Bar.orbit_classes L χ.ker R _ hn tailBefore tail_asymm
    (fun g _ => hr g) vs (fun i j k h => hr _ _ _ (hs j k h)) ?_
  rintro i j ⟨g,hg,hij⟩
  have hf : χ ((lift j)⁻¹ * (g * lift i)) = 1 := by
    apply hfix
    intro k
    have hij_k := hij k
    change L.act g (L.act (lift i) (a.val k)) = L.act (lift j) (a.val k) at hij_k
    rw [L.mul,L.mul,hij_k,← L.mul,inv_mul_cancel,L.one]
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hg,one_mul,inv_mul_eq_one] at hf
  have h := congrArg Multiplicative.toAdd hf
  rw [hl,hl] at h
  omega

/-- The kernel fails the finite-resolution test in the same degree. -/
theorem circle_kernel_not_fp :
    ¬ TypeFP (χ.comp (SemidirectProduct.rightHom : ProductGroup L →* H)).ker R (weight v) :=
  not_fp_of_classes (circle_kernel_classes L φ he ha χ onto R v hv hk)
end CircleObstruction

/-- Carry the chart at one circle point to any other, prescribing a full
copy of the interval action inside the charts. -/
theorem chart_transport (r s : CX) (f : F) :
    ∃ t : T, act t r = s ∧ ∀ x, localMap t r x = action.go f x := by
  let t := translate s.val * periodize f * translate (-r.val)
  have he : t.val r.val = s.val := by
    change (periodize f).val (r.val + -r.val) + s.val = s.val
    rw [add_neg_cancel,periodize_apply _ _ le_rfl zero_le_one,fixes_zero,zero_add]
  refine ⟨t,?_,?_⟩
  · change pt (t.val r.val) = s
    rw [he,pt_val]
  intro x
  apply Subtype.ext
  change t.val (r.val + x.val) - t.val r.val = f.val x.val
  rw [he]
  change (periodize f).val (r.val + x.val + -r.val) + s.val - s.val = f.val x.val
  rw [add_sub_cancel_right,add_right_comm,add_neg_cancel,zero_add,periodize_apply f _ x.property.1.le
    x.property.2.le]

theorem chart_actor (r s : CX) (g : Actors action d) :
    ∃ t : ActorsC d, t.2 = g.2 ∧ ∀ a, moveArrow t (r,a) = (s,shift action g a) := by
  obtain ⟨t,ht,hm⟩ := chart_transport r s g.1.right
  let b := Finsupp.mapDomain (point s) (B g)
  have hb (x : Points) : b (act t (point r x)) = B g (action.go g.1.right x) := by
    rw [act_point,ht,hm]
    exact Finsupp.mapDomain_apply_of_injective (point_inj s) _ _
  refine ⟨(⟨Multiplicative.ofAdd b,t⟩,g.2),rfl,?_⟩
  intro a
  refine Prod.ext ht (Arrow.ext rfl (hm _) (hm _) rfl ?_)
  change a.k + (b (act t (point r a.x)) - b (act t (point r a.y))) +
    pair (step a.c) (Z g) = (shift action g a).k
  rw [hb,hb]
  rfl

def uncut (a : Cliques (circleGraph d) n) : Cliques (arrows action d) n :=
  ⟨fun i => (a.val i).2, fun i j h => (a.property i j h).2⟩

theorem common_cut (a : Cliques (circleGraph d) n) :
    ∃ r : CX, ∀ i, (a.val i).1 = r := by
  by_cases h : 0 < n
  · let j : Fin n := ⟨0,h⟩
    exact ⟨(a.val j).1,fun i => if e : i = j then congrArg (fun k => (a.val k).1) e else (a.property i j e).1⟩
  · exact ⟨pt 0,fun i => False.elim (h (Nat.zero_lt_of_lt i.isLt))⟩

/-- The circle takes all its finite clique orbit bounds from the interval. -/
theorem circle_orbits (hd : 0 < d) (m : ℕ) : OrbitTest (circleGraph d) ⊤ m := by
  let : Infinite Points := infinite_points
  have ho := (action_test action hd ⊤ m).mpr (all_translations oligo d m)
  intro n hn
  obtain ⟨k,c,hc⟩ := ho n hn
  refine ⟨k, fun a => c (uncut a), ?_⟩
  intro a b he
  obtain ⟨g,_,hg⟩ := hc (uncut a) (uncut b) he
  obtain ⟨r,hr⟩ := common_cut a
  obtain ⟨s,hs⟩ := common_cut b
  obtain ⟨t,_,ht⟩ := chart_actor r s g
  refine ⟨t,trivial,?_⟩
  intro i
  have h' : shift action g (a.val i).2 = (b.val i).2 := hg i
  change moveArrow t (a.val i) = b.val i
  calc
    _ = moveArrow t (r,(a.val i).2) := congrArg _ (Prod.ext (hr i) rfl)
    _ = (s,(b.val i).2) := by rw [ht,h']
    _ = _ := Prod.ext (hs i).symm rfl

theorem circle_nonvanishing (w : Fin d → ℝ) (hnv : Nonvanishing action w m)
    (a : Cliques (circleGraph d) n) (hn : n ≤ m) :
    ∃ t ∈ pointFix (circleGraph d) ⊤ a.val, evalR w t.2.toAdd ≠ 0 := by
  obtain ⟨g,hg,hz⟩ := hnv n hn (uncut a)
  obtain ⟨r,hr⟩ := common_cut a
  obtain ⟨t,ht,hm⟩ := chart_actor r r g
  refine ⟨t,⟨trivial,?_⟩,by rw [ht];exact hz⟩
  intro i
  have h' : shift action g (a.val i).2 = (a.val i).2 := hg.2 i
  change moveArrow t (a.val i) = a.val i
  calc
    _ = moveArrow t (r,(a.val i).2) := congrArg _ (Prod.ext (hr i) rfl)
    _ = (r,(a.val i).2) := by rw [hm,h']
    _ = _ := Prod.ext (hr i).symm rfl

theorem circle_character (w : Fin d → ℝ) (hw : w ≠ 0) :
    RealCharacter (ActorsC d) (fun g => evalR w g.2.toAdd) := by
  refine ⟨fun g h => ?_,?_⟩
  · change evalR w (g.2.toAdd + h.2.toAdd) = _
    simp [evalR,mul_add,sum_add_distrib]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    refine ⟨(1,Multiplicative.ofAdd (step (i,false))),?_⟩
    change evalR w (step (i,false)) ≠ 0
    simpa [evalR,step,mul_ite] using hi

theorem circle_center (w : Fin d → ℝ) (hw : w ≠ 0) :
    ∃ z : ActorsC d, 0 < evalR w z.2.toAdd ∧ ∀ g, Commute z g := by
  obtain ⟨g,hg⟩ := (circle_character w hw).2
  have cent (u : Vec d) (b : ActorsC d) :
      Commute ((1,Multiplicative.ofAdd u) : ActorsC d) b :=
    Prod.ext ((one_mul _).trans (mul_one _).symm) (mul_comm _ _)
  rcases lt_or_gt_of_ne hg with hn|hn
  · exact ⟨(1,Multiplicative.ofAdd (-g.2.toAdd)), by
      change 0 < evalR w (-g.2.toAdd)
      simpa [evalR,sum_neg_distrib] using neg_pos.mpr hn, cent _⟩
  · exact ⟨(1,g.2),hn,cent _⟩

/-- The sufficient half of the degree-one formula for the circle model. -/
theorem circle_sigma_one [Group.FG (ActorsC d)] (hd : 0 < d)
    (R : Type) [CommRing R] (w : Fin d → ℝ) (hw : w ≠ 0)
    (h : ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v) :
    Resolution.HomSigma (ProductGroup (circleGraph d)) R
      (fun g => evalR w g.right.2.toAdd) 1 := by
  let : Infinite Points := infinite_points
  have hm := (stabilizer_rays action hd w hw 1).mpr h
  apply Resolution.sigma_one_graph (circleGraph d) _ (circle_character w hw)
    (circle_orbits hd 1) _ (circle_center w hw) R
  intro v
  let a : Cliques (circleGraph d) 1 :=
    ⟨fun _ => v,fun i j hne => False.elim (hne (Subsingleton.elim i j))⟩
  obtain ⟨g,hg,hχ⟩ := circle_nonvanishing w hm a le_rfl
  exact ⟨g,hg.2 0,hχ⟩

/-- The absolute circle endpoints of an arbitrary tuple of arrows. -/
def circleMarks (a : Fin n → Vertex d) : Finset CX :=
  (univ.image (fun i => point (a i).1 (a i).2.x)) ∪
  (univ.image (fun i => point (a i).1 (a i).2.y))

theorem fixed_circle_marks (a : Fin n → Vertex d) (g : pointFix (circleGraph d) ⊤ a)
    (x : CX) (hx : x ∈ circleMarks a) : act g.val.1.right x = x := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [act_point]
    exact congrArg (fun v : Vertex d => point v.1 v.2.x) (g.property.2 i)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [act_point]
    exact congrArg (fun v : Vertex d => point v.1 v.2.y) (g.property.2 i)

/-- Realize the same translation by a central element of the tuple stabilizer,
by keeping only the lamp values at its fixed endpoints. -/
theorem central_circle_rep (a : Fin n → Vertex d) (g : pointFix (circleGraph d) ⊤ a) :
    ∃ b : pointFix (circleGraph d) ⊤ a, b.val.2 = g.val.2 ∧ ∀ t, Commute b t := by
  let u := Finsupp.filter (fun x => x ∈ circleMarks a) g.val.1.left.toAdd
  have hu (x : CX) (h : x ∈ circleMarks a) : u x = g.val.1.left.toAdd x :=
    Finsupp.filter_apply_pos _ _ h
  let b : ActorsC d := (⟨Multiplicative.ofAdd u,1⟩,g.val.2)
  have hb : b ∈ pointFix (circleGraph d) ⊤ a := by
    refine ⟨trivial,fun i => ?_⟩
    have hx : point (a i).1 (a i).2.x ∈ circleMarks a :=
      mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have hy : point (a i).1 (a i).2.y ∈ circleMarks a :=
      mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    refine Prod.ext (act_one _) (Arrow.ext rfl (local_one _ _) (local_one _ _) rfl ?_)
    change (a i).2.k + (u (act 1 (point (a i).1 (a i).2.x)) -
      u (act 1 (point (a i).1 (a i).2.y))) + pair (step (a i).2.c) g.val.2.toAdd = _
    rw [act_one,act_one,hu _ hx,hu _ hy,← fixed_circle_marks a g _ hx,
      ← fixed_circle_marks a g _ hy]
    exact congrArg (fun v : Vertex d => v.2.k) (g.property.2 i)
  refine ⟨⟨b,hb⟩,rfl,?_⟩
  intro t
  have ht : gaugeAction t.val.1.right (Multiplicative.ofAdd u) = Multiplicative.ofAdd u := by
    apply congrArg Multiplicative.ofAdd
    apply Finsupp.ext
    intro x
    change Finsupp.domCongr (act t.val.1.right) u x = u x
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
    let e := act t.val.1.right
    change u (e.symm x) = u x
    by_cases hx : x ∈ circleMarks a
    · rw [e.symm_apply_eq.mpr (fixed_circle_marks a t x hx).symm]
    · have hh : e.symm x ∉ circleMarks a := by
        intro h
        have he : e (e.symm x) = e.symm x := fixed_circle_marks a t _ h
        rw [e.apply_symm_apply] at he
        exact hx (he.symm ▸ h)
      exact (Finsupp.filter_apply_neg _ _ hh).trans (Finsupp.filter_apply_neg _ _ hx).symm
  apply Subtype.ext
  apply Prod.ext _ (mul_comm g.val.2 t.val.2)
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd u * gaugeAction 1 t.val.1.left =
      t.val.1.left * gaugeAction t.val.1.right (Multiplicative.ofAdd u)
    rw [ht,map_one]
    exact mul_comm _ _
  · exact (one_mul _).trans (mul_one _).symm

theorem circle_central_witnesses (w : Fin d → ℝ) (hnv : Nonvanishing action w m)
    (n : ℕ) (hn : n ≤ m) (a : Cliques (circleGraph d) n) :
    ∃ b : pointFix (circleGraph d) ⊤ a.val,
      (∀ t, Commute b t) ∧ 0 < evalR w b.val.2.toAdd := by
  obtain ⟨g,hg,hχ⟩ := circle_nonvanishing w hnv a hn
  obtain ⟨b,hb,hc⟩ := central_circle_rep a.val ⟨g,hg⟩
  have hnz : evalR w b.val.2.toAdd ≠ 0 := by rw [hb]; exact hχ
  rcases lt_or_gt_of_ne hnz with h | h
  · refine ⟨b⁻¹,fun t => (hc t).inv_left,?_⟩
    change 0 < evalR w (-b.val.2.toAdd)
    simpa [evalR,sum_neg_distrib] using neg_pos.mpr h
  · exact ⟨b,hc,h⟩

/-- Recenter a lift at the two endpoints of its chart to get an element
of the interval group. -/
theorem inside_chart (r : CX) (t : T) :
    ∃ f : F, ∀ x, localMap t r x = action.go f x := by
  let u := translate (-t.val r.val) * t * translate r.val
  have hu : u.val 0 = 0 := by
    change t.val (0 + r.val) + -t.val r.val = 0
    rw [zero_add,add_neg_cancel]
  obtain ⟨f,hf⟩ := periodize_range u hu
  refine ⟨f,fun x => Subtype.ext ?_⟩
  change t.val (r.val + x.val) - t.val r.val = f.val x.val
  rw [←periodize_apply f x.val x.property.1.le x.property.2.le,hf,add_comm,sub_eq_add_neg]
  rfl

theorem interval_actor (r : CX) (t : ActorsC d) :
    ∃ g : Actors action d, g.2 = t.2 ∧
      ∀ a, (moveArrow t (r,a)).2 = shift action g a := by
  obtain ⟨f,hf⟩ := inside_chart r t.1.right
  let s := act t.1.right r
  let b := Finsupp.comapDomain (point s) t.1.left.toAdd (point_inj s).injOn
  have hb (x : Points) : t.1.left.toAdd (act t.1.right (point r x)) = b (action.go f x) := by
    rw [act_point,hf]
    rfl
  refine ⟨(⟨Multiplicative.ofAdd b,f⟩,t.2),rfl,fun a => Arrow.ext rfl (hf _) (hf _) rfl ?_⟩
  simp only [moveArrow,shift,hb]
  rfl

def circleOver (D₀ : AddSubgroup (Vec d)) : Subgroup (ActorsC d) where
  carrier := {g | g.2.toAdd ∈ D₀}
  one_mem' := D₀.zero_mem
  mul_mem' {g h} hg hh := D₀.add_mem (show g.2.toAdd ∈ D₀ from hg) (show h.2.toAdd ∈ D₀ from hh)
  inv_mem' {g} hg := D₀.neg_mem (show g.2.toAdd ∈ D₀ from hg)

def withCut (r : CX) (a : Cliques (arrows action d) n) : Cliques (circleGraph d) n :=
  ⟨fun i => (r,a.val i),fun i j hij => ⟨rfl,a.property i j hij⟩⟩

/-- There is no gain or loss of finite orbit bounds on adding the cut
and allowing the lift group. This holds for every translation subgroup. -/
theorem circle_threshold (hd : 0 < d) (D₀ : AddSubgroup (Vec d)) (m : ℕ) :
    OrbitTest (circleGraph d) (circleOver D₀) m ↔ Avoids D₀ m := by
  let : Infinite Points := infinite_points
  rw [←graph_threshold action oligo hd D₀ m]
  constructor
  · intro ho n hn
    obtain ⟨k,c,hc⟩ := ho n hn
    let r := pt 0
    refine ⟨k,fun a => c (withCut r a),?_⟩
    intro a b he
    obtain ⟨t,ht,hm⟩ := hc (withCut r a) (withCut r b) he
    obtain ⟨g,hg,hf⟩ := interval_actor r t
    have hg' : g.2.toAdd ∈ D₀ := by rw [hg];exact ht
    exact ⟨g,hg',fun i => (hf _).symm.trans (congrArg Prod.snd (hm i))⟩
  · intro ho n hn
    obtain ⟨k,c,hc⟩ := ho n hn
    refine ⟨k,fun a => c (uncut a),?_⟩
    intro a b he
    obtain ⟨g,hz,hg⟩ := hc (uncut a) (uncut b) he
    obtain ⟨r,hr⟩ := common_cut a
    obtain ⟨s,hs⟩ := common_cut b
    obtain ⟨t,ht,hm⟩ := chart_actor r s g
    have ht' : t.2.toAdd ∈ D₀ := by rw [ht];exact hz
    refine ⟨t,ht',?_⟩
    intro i
    have h' : shift action g (a.val i).2 = (b.val i).2 := hg i
    change moveArrow t (a.val i) = b.val i
    calc
      _ = moveArrow t (r,(a.val i).2) := congrArg _ (Prod.ext (hr i) rfl)
      _ = (s,(b.val i).2) := by rw [hm,h']
      _ = _ := Prod.ext (hs i).symm rfl

/-- Central positive elements give exactly the same test in the circle
model as arbitrary nonzero witnesses do for the interval action. -/
theorem circle_central_rays (hd : 0 < d) (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    (∀ n ≤ m, ∀ a : Cliques (circleGraph d) n, ∃ b : pointFix (circleGraph d) ⊤ a.val,
      (∀ t, Commute b t) ∧ 0 < evalR w b.val.2.toAdd) ↔
    ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by
  let : Infinite Points := infinite_points
  rw [← stabilizer_rays action hd w hw m]
  refine ⟨?_,fun h => circle_central_witnesses w h⟩
  intro h n hn a
  let r := pt 0
  obtain ⟨b,_,hp⟩ := h n hn (withCut r a)
  obtain ⟨g,hg,hf⟩ := interval_actor r b.val
  refine ⟨g,⟨trivial,fun i => (hf _).symm.trans (congrArg Prod.snd (b.property.2 i))⟩,?_⟩
  change evalR w g.2.toAdd ≠ 0
  rw [hg]
  exact hp.ne'

section CircleAntipode

open SymmPair

/-- Negate the lamp function and the translation vector, retaining the
motion of the circle. -/
def negateActor (g : ActorsC d) : ActorsC d :=
  (⟨g.1.left⁻¹,g.1.right⟩,g.2⁻¹)

theorem negateActor_mul (g h : ActorsC d) :
    negateActor (g*h) = negateActor g * negateActor h := by
  refine Prod.ext (SemidirectProduct.ext ?_ rfl) ?_
  · change (g.1.left * gaugeAction g.1.right h.1.left)⁻¹ =
      g.1.left⁻¹ * gaugeAction g.1.right h.1.left⁻¹
    rw [mul_inv_rev,map_inv,mul_comm]
  · change (g.2 * h.2)⁻¹ = g.2⁻¹ * h.2⁻¹
    rw [mul_inv_rev,mul_comm]

private theorem negateActor_flip (g : ActorsC d) :
    negateActor (flipAct g) = flipAct (negateActor g) := by
  refine Prod.ext (SemidirectProduct.ext ?_ rfl) rfl
  change ((Multiplicative.ofAdd (Finsupp.domCongr negC g.1.left.toAdd))⁻¹)⁻¹ =
    (Multiplicative.ofAdd (Finsupp.domCongr negC (-g.1.left.toAdd)))⁻¹
  rw [map_neg]
  rfl

def negateVertex (a : Vertex d) : Vertex d := (a.1,flipArrow a.2)

theorem negate_move (g : ActorsC d) (a : Vertex d) :
    negateVertex (moveArrow g a) = moveArrow (negateActor g) (negateVertex a) := by
  refine Prod.ext rfl (Arrow.ext rfl rfl rfl rfl ?_)
  have hb : (negateActor g).1.left.toAdd = -g.1.left.toAdd := rfl
  have hz : (negateActor g).2.toAdd = -g.2.toAdd := rfl
  have hr : (negateActor g).1.right = g.1.right := rfl
  simp only [negateVertex, flipArrow, moveArrow, hb, hz, hr, neg_apply,
    pair, Pi.neg_apply, mul_neg, sum_neg_distrib]
  ring

/-- Negating the integer labels of the arrows matches negating both kinds
of additive coordinates in the acting group. -/
def negativePair (d : ℕ) : SymmPair (circleGraph d) where
  e := negateActor
  p := negateVertex
  e_mul := negateActor_mul
  e_inv _ := Prod.ext (SemidirectProduct.ext (inv_inv _) rfl) (inv_inv _)
  p_edge _ _ h := h
  p_inv _ := Prod.ext rfl (Arrow.ext rfl rfl rfl rfl (neg_neg _))
  equiv := negate_move

private theorem alpha_commute {L : GraphAction H V} (s t : SymmPair L)
    (he : ∀ g, s.e (t.e g) = t.e (s.e g)) (hp : ∀ v, s.p (t.p v) = t.p (s.p v)) :
    Commute (alpha L s) (alpha L t) := by
  have hf : (relabel L s).comp (relabel L t) =
      (relabel L t).comp (relabel L s) := by
    apply PresentedGroup.ext
    intro v
    change relabel L s (relabel L t (letter L v)) = relabel L t (relabel L s (letter L v))
    rw [relabel_letter, relabel_letter, relabel_letter, relabel_letter, hp]
  exact MulEquiv.ext fun g => SemidirectProduct.ext (DFunLike.congr_fun hf g.left) (he g.right)

private theorem alpha_reverse {L : GraphAction H V} (s : SymmPair L) :
    Commute (alpha L s) (beta L) := by
  have hf : (relabel L s).comp (reverseLetters L) =
      (reverseLetters L).comp (relabel L s) := by
    apply PresentedGroup.ext
    intro v
    change relabel L s (reverseLetters L (letter L v)) =
      reverseLetters L (relabel L s (letter L v))
    rw [reverse_letter, map_inv, relabel_letter, reverse_letter]
  exact MulEquiv.ext fun g => SemidirectProduct.ext (DFunLike.congr_fun hf g.left) rfl

private theorem negative_commute (d : ℕ) (q : Q) :
    Commute (alpha (circleGraph d) (negativePair d)) (holAction d q) := by
  change Commute _ ((if (hol q).toAdd.1 = 1 then alpha (circleGraph d) (symmetry d) else 1) *
    (if (hol q).toAdd.2 = 1 then beta (circleGraph d) else 1))
  apply Commute.mul_right
  · split
    · exact alpha_commute _ _ negateActor_flip (fun _ => rfl)
    · exact Commute.one_right _
  · split
    · exact alpha_reverse _
    · exact Commute.one_right _

/-- This symmetry fixes the entire affine factor. -/
def negateGroup (d : ℕ) : MulAut (G d) where
  toFun g := ⟨alpha (circleGraph d) (negativePair d) g.left, g.right⟩
  invFun g := ⟨alpha (circleGraph d) (negativePair d) g.left, g.right⟩
  left_inv g := SemidirectProduct.ext ((alpha (circleGraph d) (negativePair d)).left_inv g.left) rfl
  right_inv g := SemidirectProduct.ext ((alpha (circleGraph d) (negativePair d)).left_inv g.left) rfl
  map_mul' g h := by
    let a := alpha (circleGraph d) (negativePair d)
    refine SemidirectProduct.ext ?_ rfl
    change a (g.left * holAction d g.right h.left) = a g.left * holAction d g.right (a h.left)
    rw [map_mul]
    exact congrArg (a g.left * ·) (DFunLike.congr_fun (negative_commute d g.right).eq h.left)

/-- A single involution induces the antipodal map on the lattice quotient. -/
theorem antipodal (d : ℕ) :
    ∃ e : MulAut (G d), Function.Involutive e ∧ ∀ g, project d (e g) = (project d g)⁻¹ :=
  ⟨negateGroup d, (negateGroup d).left_inv, fun _ => rfl⟩

end CircleAntipode

section IntegralObstruction
open Resolution

/-- The integral character on the final group determined by a covector. -/
def integral (v : Vec d) : G d →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (pair v (project d g).toAdd)
  map_one' := congrArg Multiplicative.ofAdd (pair_zero v)
  map_mul' g h := by
    rw [map_mul,toAdd_mul]
    simp [pair,mul_add,sum_add_distrib]

theorem integral_onto (v : Vec d) (hv : Primitive v) : Surjective (integral v) := by
  obtain ⟨z,hz⟩ := hv
  intro k
  refine ⟨embed d (Multiplicative.ofAdd (k.toAdd • z)),?_⟩
  change Multiplicative.ofAdd (pair v (k.toAdd • z)) = k
  rw [pair_zsmul,hz,one_mul]
  rfl

/-- The holonomy-kernel product has both obstructions. Its four cosets
have representatives of height zero for every translation character. -/
private theorem integral_obstructions (R : Type) [CommRing R] [Nontrivial R]
    (v : Vec d) (hv : Primitive v) :
    (¬ TypeFP (integral v).ker R (weight v)) ∧
      ¬ TypeFP (positive (integral v)) R (weight v) := by
  let L := circleGraph d
  let s := symmetry d
  let ι := includeExpanded L s
  let φ : ActorsC d × hol.ker →* ActorsC d := MonoidHom.fst _ _
  let χ : ActorsC d × hol.ker →* Multiplicative ℤ :=
    ((integral v).comp ι).comp SemidirectProduct.inr
  have onto : Surjective χ := by
    intro k
    obtain ⟨g,hg⟩ := integral_onto v hv k
    exact ⟨(g.left.right,1),hg⟩
  have hn : v ≠ 0 := by
    rintro rfl
    obtain ⟨z,hz⟩ := hv
    simp [pair] at hz
  have hk : ∀ g, pair v (φ g).2.toAdd = 0 → χ g = 1 :=
    fun _ h => congrArg Multiplicative.ofAdd h
  obtain ⟨r,_,hr⟩ := includeExpanded_transversal L s
  let t : HQ → G d := fun i => SemidirectProduct.inr (r i)
  have ht : ∀ i, integral v (t i) = 1 := fun _ =>
    congrArg Multiplicative.ofAdd (pair_zero v)
  constructor
  · intro h
    exact circle_kernel_not_fp (expanded L) φ (fun _ _ h => h) (fun _ _ => rfl)
      χ onto R v hn hk (typeFP_restrict_kernel ι t hr (integral v) ht h)
  · intro h
    exact circle_not_fp (expanded L) φ (fun _ _ h => h) (fun _ _ => rfl)
      χ onto R v hn hk (typeFP_restrict_positive ι t hr (integral v) ht h)

theorem integral_not_fp (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v) :
    ¬ TypeFP (integral v).ker R (weight v) :=
  (integral_obstructions R v hv).1

theorem half_not_fp (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v) :
    ¬ TypeFP (positive (integral v)) R (weight v) :=
  (integral_obstructions R v hv).2

theorem pull_necessary (R : Type) [CommRing R] [Nontrivial R] (w : Fin d → ℝ) (m : ℕ)
    (hs : HomSigma (G d) R (pull w) m) :
    ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by
  obtain ⟨hc,hfp⟩ := hs
  rintro v hv hm ⟨t,ht,he⟩
  have hscale (g : G d) : pull w g = t * ((integral v g).toAdd : ℝ) := by
    change evalR w (project d g).toAdd = t * (pair v (project d g).toAdd : ℝ)
    simp only [evalR,pair,Int.cast_sum,Int.cast_mul,mul_sum,he,mul_assoc]
  have e : nonnegative (pull w) hc = positive (integral v) := by
    ext g
    change 0 ≤ pull w g ↔ 0 ≤ (integral v g).toAdd
    rw [hscale,mul_nonneg_iff_of_pos_left ht]
    exact_mod_cast (Iff.rfl : 0 ≤ (integral v g).toAdd ↔ _)
  rw [e] at hfp
  exact half_not_fp R v hv (typeFP_of_le hm hfp)
end IntegralObstruction

open Resolution in
/-- The two rays of a discrete character test finite generation of its kernel.
For a primitive integral coordinate vector the only excluded case in degree
one is a signed coordinate projection. -/
theorem kernel_fg_iff (v : Vec d) (hv : Primitive v)
    (χ : G d →* Multiplicative ℤ) (hχ : Surjective χ)
    (he : ∀ g, (χ g).toAdd = pair v (project d g).toAdd)
    (hs : ∀ w : Fin d → ℝ, w ≠ 0 → (HomSigma (G d) ℤ (pull w) 1 ↔
      ∀ u : Vec d, Primitive u → weight u ≤ 1 → ¬ OnRay w u)) :
    Group.FG χ.ker ↔ 1 < weight v := by
  let w (i : Fin d) := (v i:ℝ)
  have hw : w ≠ 0 := by
    intro hz
    have hv0 : v = 0 := by
      funext i
      exact Int.cast_eq_zero.mp (show (v i:ℝ) = 0 from congrFun hz i)
    obtain ⟨z,hz'⟩ := hv
    simp [hv0,pair] at hz'
  have hp : (fun g => ((χ g).toAdd:ℝ)) = pull w := by
    funext g
    simp only [he,pull,evalR,pair,Int.cast_sum,Int.cast_mul,w]
  have hn : (fun g => -((χ g).toAdd:ℝ)) = pull (-w) := by
    funext g
    simp only [he,pull,evalR,pair,Int.cast_sum,Int.cast_mul,w,Pi.neg_apply,neg_mul,sum_neg_distrib]
  have hc : Group.FG χ.ker ↔ TypeFP χ.ker ℤ 1 :=
    ⟨fun hh => @fp_one_of_fg χ.ker _ hh ℤ _,fg_of_fp_one _ _⟩
  rw [hc,discrete_hom_sigma_one χ hχ ℤ,hp,hn,hs w hw,hs (-w) (neg_ne_zero.mpr hw)]
  constructor
  · intro h
    by_contra! hsmall
    exact h.1 v hv hsmall ⟨1,one_pos,fun i => (one_mul _).symm⟩
  intro hlarge
  have ho := full_order_oligo (X:=ℚ)
  have ha := (orbit_threshold ho (perp v) 1).mp ((primitive_threshold ho hv 1).mpr hlarge)
  have avoid (u : Vec d) (hu : Primitive u) (ht : weight u ≤ 1) :
      ¬ OnLine w u := by
    have hne : u ≠ 0 := by
      rintro rfl
      obtain ⟨z,hz⟩ := hu
      simp [pair] at hz
    obtain ⟨z,hz,hne'⟩ := ha u hne ht
    change pair v z = 0 at hz
    rintro ⟨t,ht'⟩
    have heq : (pair v z:ℝ) = t * (pair u z:ℝ) := by
      rw [show (pair v z:ℝ) = evalR w z by simp [pair,evalR,w]]
      simp only [evalR,pair,Int.cast_sum,Int.cast_mul,mul_sum,ht',mul_assoc]
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hw (funext fun i => (ht' i).trans (zero_mul _))
    rw [hz,Int.cast_zero] at heq
    exact hne' (Int.cast_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left ht0))
  constructor
  · rintro u hu ht ⟨t,_,heq⟩
    exact avoid u hu ht ⟨t,heq⟩
  · rintro u hu ht ⟨t,_,heq⟩
    exact avoid u hu ht ⟨-t,fun i => by simpa using congrArg Neg.neg (heq i)⟩

section ProperCovers
open Bar Resolution

/-- Pass to the cyclic cover of index n+2 without changing the kernel. -/
theorem proper_transfer {J : Type} [Group J] (χ : J →* Multiplicative ℤ)
    (hs : Surjective χ) (n : ℕ) :
    ∃ (K : Subgroup J) (f : K →* Multiplicative ℤ),
      K.index = n+2 ∧ Surjective f ∧ Nonempty (f.ker ≃* χ.ker) := by
  obtain ⟨K,hi,_,f,hf,e⟩ := finite_cover χ hs n
  exact ⟨K,f,hi,hf,e⟩

/-- The covers associated to a sequence of epimorphisms have pairwise
distinct indices. All kernel finiteness degrees and the independent
cohomology classes transfer over every coefficient ring. -/
theorem proper_family_transfer {J : Type} [Group J]
    (χ : ℕ → J →* Multiplicative ℤ) (hs : ∀ n, Surjective (χ n)) :
    ∃ K : ℕ → Subgroup J, Injective K ∧
      ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
        Surjective f ∧ Nonempty (f.ker ≃* (χ n).ker) ∧
        (Group.FG f.ker ↔ Group.FG (χ n).ker) ∧
        (∀ m, TypeF f.ker m ↔ TypeF (χ n).ker m) ∧
        ∀ (R : Type) [CommRing R] (m : ℕ),
          (TypeFP f.ker R m ↔ TypeFP (χ n).ker R m) ∧
          (IndependentClasses f.ker R m ↔ IndependentClasses (χ n).ker R m) := by
  have equivF {A B : Type} [Group A] [Group B] {i : ℕ} (e : A ≃* B)
      (h : TypeF A i) : TypeF B i := by
    obtain ⟨Y,t,t2,conn,cw,hc,⟨y,⟨f⟩⟩,he⟩ := h
    exact ⟨Y,t,t2,conn,cw,hc,⟨y,⟨f.trans e⟩⟩,he⟩
  choose K hK using (fun n => finite_cover (χ n) (hs n) n)
  refine ⟨K,?_,?_⟩
  · intro i j he
    have hi := (hK i).1
    rw [he,(hK j).1] at hi
    omega
  · intro n
    obtain ⟨hi,hp,f,hf,⟨e⟩⟩ := hK n
    refine ⟨hi,hp,f,hf,⟨e⟩,isMulFG_congr e,fun _ => ⟨equivF e,equivF e.symm⟩,?_⟩
    intro R _ m
    exact ⟨typeFP_equiv e,transport_classes e.symm,transport_classes e⟩

end ProperCovers

open Resolution

theorem G_fg (hd : 0 < d) : Group.FG (G d) := by
  let : Group.FG (ActorsC d) := actorsC_fg d
  let : Group.FG Q := Q_fg
  have hp : Group.FG (P d) := productGroup_fg (circleGraph d) (circle_orbits hd 1)
  obtain ⟨s,hs,ht⟩ := Group.exists_finite_of_isMulFG (P d)
  let := hs.fintype
  apply finite_semidirect (holAction d) (fun u : s => u.val)
  · intro J hj x
    have hle : Subgroup.closure s ≤ J := (Subgroup.closure_le _).mpr (fun g hg => hj ⟨g,hg⟩)
    rw [ht] at hle
    exact hle (Subgroup.mem_top x)
  · apply few_of_code id
    intro x y he
    exact ⟨1,by rw [map_one]; exact congrArg Subtype.val he⟩

theorem sigma_one (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
    (w : Fin d → ℝ) (hw : w ≠ 0) :
    HomSigma (G d) R (pull w) 1 ↔
      ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v := by
  refine ⟨pull_necessary R w 1, fun h => ?_⟩
  let : Group.FG (ActorsC d) := actorsC_fg d
  let : Group.FG Q := Q_fg
  apply sigma_one_semidirect (holAction d) _ (pull_real w hw) _ R
  · exact circle_sigma_one hd R w hw h
  · intro k
    change evalR w 0 = 0
    simp [evalR]

theorem integral_fg (hd : 0 < d) (v : Vec d) (hv : Primitive v) :
    Group.FG (integral v).ker ↔ 1 < weight v :=
  kernel_fg_iff v hv _ (integral_onto v hv) (fun _ => rfl) (sigma_one hd ℤ)

/-- Each member of the family has the specified finite index in the same
rank-two example, and all of its integral obstructions hold simultaneously. -/
theorem covers :
    ∃ K : ℕ → Subgroup (G 2), Injective K ∧
      ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
        Surjective f ∧ Nonempty (f.ker ≃* (integral (slope n)).ker) ∧
        (Group.FG f.ker ↔ 0 < n) ∧ ∀ (R : Type) [CommRing R] [Nontrivial R],
          ¬ TypeFP f.ker R (n+1) := by
  have hv (n : ℕ) : Primitive (slope n) := ⟨step (1,false),by simp [pair,step,slope]⟩
  have hw (n : ℕ) : weight (slope n) = n+1 := by simp [weight,Fin.sum_univ_two,slope]
  obtain ⟨K,hi,hh⟩ := proper_family_transfer (fun n => integral (slope n))
    (fun n => integral_onto _ (hv n))
  refine ⟨K,hi,fun n => ?_⟩
  obtain ⟨hK,hne,f,hf,e,hg,_,hp⟩ := hh n
  refine ⟨hK,hne,f,hf,e,?_,fun R _ _ h => ?_⟩
  · rw [hg,integral_fg (by decide) _ (hv n),hw]
    omega
  · apply integral_not_fp R _ (hv n)
    rw [hw]
    exact (hp R _).1.mp h

/-- Pointwise stabilizer of the cut and a finite list of marked points
in its open chart. -/
def cutKeep (r : CX) (s : Finset Points) : Subgroup T where
  carrier := {g | act g r = r ∧ ∀ x ∈ s, act g (point r x) = point r x}
  one_mem' := ⟨act_one _,fun _ _ => act_one _⟩
  mul_mem' {g h} hg hh := by
    refine ⟨?_,fun x hx => ?_⟩
    · rw [act_mul,hh.1,hg.1]
    · rw [act_mul,hh.2 x hx,hg.2 x hx]
  inv_mem' {g} hg := by
    have hi (x : CX) (h : act g x = x) : act g⁻¹ x = x := by
      calc
        _ = act g⁻¹ (act g x) := congrArg _ h.symm
        _ = x := by rw [← act_mul,inv_mul_cancel,act_one]
    exact ⟨hi _ hg.1,fun x hx => hi _ (hg.2 _ hx)⟩

def cutLift (r : CX) (n : ℤ) (f : F) : T :=
  translate (r.val+n) * periodize f * translate (-r.val)

theorem cutLift_apply (r : CX) (n : ℤ) (f : F) (x : D) :
    (cutLift r n f).val x = (periodize f).val (x-r.val) + (r.val + n) := by
  rw [sub_eq_add_neg]
  rfl

theorem cutLift_act (r : CX) (n : ℤ) (f : F) :
    act (cutLift r n f) r = r := by
  change pt ((cutLift r n f).val r.val) = r
  rw [cutLift_apply,sub_self,periodize_apply _ _ le_rfl zero_le_one,fixes_zero,
    zero_add,pt_add_int,pt_val]

theorem cutLift_point (r : CX) (n : ℤ) (f : F) (x : Points) :
    act (cutLift r n f) (point r x) = point r (action.go f x) := by
  unfold point
  rw [act_pt,cutLift_apply,add_sub_cancel_left,periodize_apply _ _ x.property.1.le x.property.2.le,
    ← add_assoc,pt_add_int,add_comm]
  rfl

theorem cutLift_mul (r : CX) (n m : ℤ) (f g : F) :
    cutLift r (n+m) (f*g) = cutLift r n f * cutLift r m g := by
  apply t_ext
  intro x _ _
  change (cutLift r (n+m) (f*g)).val x = (cutLift r n f).val ((cutLift r m g).val x)
  rw [cutLift_apply,cutLift_apply,cutLift_apply,map_mul,Int.cast_add,
    show (periodize g).val (x-r.val) + (r.val + m) - r.val =
      (periodize g).val (x-r.val) + m by ring,t_int]
  change (periodize f).val ((periodize g).val (x-r.val)) + _ = _
  ring

def liftMarked (r : CX) (s : Finset Points) :
    Multiplicative ℤ × keep action s →* cutKeep r s :=
  MonoidHom.mk' (fun a => ⟨cutLift r a.1.toAdd a.2.val,cutLift_act _ _ _,by
    intro x hx
    rw [cutLift_point,a.2.property x hx]⟩)
    (fun _ _ => Subtype.ext (cutLift_mul _ _ _ _ _))

theorem liftMarked_injective (r : CX) (s : Finset Points) : Injective (liftMarked r s) := by
  intro a b h
  have he : cutLift r a.1.toAdd a.2.val = cutLift r b.1.toAdd b.2.val := congrArg Subtype.val h
  have hx (x : D) := congrArg (fun t : T => t.val x) he
  have hc := hx r.val
  rw [cutLift_apply,cutLift_apply,sub_self,periodize_apply _ _ le_rfl zero_le_one,
    periodize_apply _ _ le_rfl zero_le_one,fixes_zero,fixes_zero,zero_add,zero_add] at hc
  refine Prod.ext (Multiplicative.toAdd.injective (Int.cast_injective (add_left_cancel hc))) ?_
  apply Subtype.ext
  apply periodize_injective
  apply t_ext
  intro x _ _
  have h' := hx (x + r.val)
  rw [cutLift_apply,cutLift_apply,add_sub_cancel_right,hc] at h'
  exact add_right_cancel h'

theorem liftMarked_surjective (r : CX) (s : Finset Points) : Surjective (liftMarked r s) := by
  intro t
  let n := ⌊t.val.val r.val⌋
  have hn : t.val.val r.val = r.val + n := by
    have he : t.val.val r.val - n = r.val := congrArg Subtype.val t.property.1
    exact sub_eq_iff_eq_add.mp he
  let u := translate (-t.val.val r.val) * t.val * translate r.val
  have hu : u.val 0 = 0 := by
    change t.val.val (0 + r.val) + -t.val.val r.val = 0
    rw [zero_add,add_neg_cancel]
  obtain ⟨f,hf⟩ := periodize_range u hu
  have he : cutLift r n f = t.val := by
    apply t_ext
    intro x _ _
    rw [cutLift_apply,hf,←hn]
    change t.val.val (x - r.val + r.val) + -t.val.val r.val + t.val.val r.val = _
    rw [sub_add_cancel,neg_add_cancel_right]
  have hmem : f ∈ keep action s := by
    intro x hx
    apply point_inj r
    rw [←cutLift_point r n,he,t.property.2 x hx]
  exact ⟨(Multiplicative.ofAdd n,⟨f,hmem⟩),Subtype.ext he⟩

/-- The integer translation factor splits off the point stabilizer, and
the finite marks in the interval contribute one copy of F per gap. -/
def cutStabilizer (r : CX) (s : Finset Points) :
    cutKeep r s ≃* Multiplicative ℤ × (Fin (s.card+1) → F) :=
  (MulEquiv.ofBijective (liftMarked r s)
    ⟨liftMarked_injective r s,liftMarked_surjective r s⟩).symm.trans
      (MulEquiv.prodCongr (MulEquiv.refl _) (DyadicAction.stabilizer s))

/-- Pointwise stabilizer of any finite subset of the circle. -/
def circleKeep (s : Finset CX) : Subgroup T where
  carrier := {g | ∀ x ∈ s, act g x = x}
  one_mem' x _ := act_one x
  mul_mem' {g h} hg hh x hx := by rw [act_mul,hh _ hx,hg _ hx]
  inv_mem' {g} hg x hx := by
    calc
      _ = act g⁻¹ (act g x) := congrArg _ (hg _ hx).symm
      _ = _ := by rw [←act_mul,inv_mul_cancel,act_one]

theorem chart_surj (r y : CX) (hy : y ≠ r) : ∃ x : Points, point r x = y := by
  let z := pt (y.val - r.val)
  have he : pt (r.val+z.val) = y := by
    unfold z
    rw [add_comm,pt_add,sub_add_cancel,pt_val]
  have hne : z.val ≠ 0 := by
    intro he'
    rw [he',add_zero,pt_val] at he
    exact hy he.symm
  exact ⟨⟨z.val,lt_of_le_of_ne z.property.1 hne.symm,z.property.2⟩,he⟩

theorem chart_marks (s : Finset CX) (r : CX) (hr : r ∈ s) :
    ∃ t : Finset Points, circleKeep s = cutKeep r t ∧ t.card+1 = s.card := by
  let u := s.erase r
  have aux (x : ↥u) : ∃ y : Points, point r y = x.val :=
    chart_surj r x.val (mem_erase.mp x.property).1
  choose f hf using aux
  refine ⟨u.attach.image f,?_,?_⟩
  · apply SetLike.ext
    intro g
    constructor
    · intro hg
      refine ⟨hg r hr,?_⟩
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      rw [hf]
      exact hg x.val (mem_of_mem_erase x.property)
    · intro hg x hx
      by_cases he : x = r
      · exact he.symm ▸ hg.1
      let a : ↥u := ⟨x,mem_erase.mpr ⟨he,hx⟩⟩
      have H := hg.2 (f a) (mem_image_of_mem _ (mem_attach u a))
      rw [hf] at H
      exact H
  · have hi : Injective f := by
      intro x y he
      apply Subtype.ext
      rw [←hf x,←hf y,he]
    rw [card_image_of_injective _ hi,card_attach]
    exact card_erase_add_one hr

/-- Every nonempty finite circle stabilizer splits into the deck translations
and one interval group for each component of the complement. -/
theorem circleKeep_equiv (s : Finset CX) (hs : s.Nonempty) :
    Nonempty (circleKeep s ≃* Multiplicative ℤ × (Fin s.card → F)) := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨t,ht,hc⟩ := chart_marks s r hr
  rw [ht,←hc]
  exact ⟨cutStabilizer r t⟩

theorem circleKeep_all (hb : BrownInput) (ht : AllF T) (km : GraphWreathInput)
    (s : Finset CX) : AllF (circleKeep s) := by
  by_cases hs : s.Nonempty
  · obtain ⟨r,hr⟩ := hs
    obtain ⟨t,hk,_⟩ := chart_marks s r hr
    rw [hk]
    exact fun m => typeF_equiv (cutStabilizer r t).symm
      (product_int (artin_criterion km) (hb t.card) m)
  · have he : circleKeep s = ⊤ := by
      apply top_unique
      exact fun _ _ x hx => False.elim (hs ⟨x,hx⟩)
    rw [he]
    exact fun m => typeF_equiv Subgroup.topEquiv.symm (ht m)

/-- Lamps zero on the marked circle points, with the lift fixing those points. -/
def mark (s : Finset CX) : Subgroup Lamps where
  carrier := {g | ∀ x ∈ s, act g.right x = x ∧ g.left.toAdd x = 0}
  one_mem' := fun x _ => ⟨act_one x,rfl⟩
  mul_mem' {g h} hg hh := by
    intro x hx
    change act (g.right * h.right) x = x ∧ (g*h).left.toAdd x = 0
    rw [act_mul,(hh x hx).1,(hg x hx).1]
    have e : (act g.right).symm x = x :=
      (act g.right).symm_apply_eq.mpr (hg x hx).1.symm
    rw [show (g*h).left.toAdd x = _ from lamp_mul (d:=0) (g,1) (h,1) x]
    change x = x ∧ g.left.toAdd x + h.left.toAdd ((act g.right).symm x) = 0
    rw [e,(hg x hx).2,(hh x hx).2,add_zero]
    exact ⟨rfl,rfl⟩
  inv_mem' {g} hg := by
    intro x hx
    have h' : act g.right⁻¹ x = x := by
      calc
        _ = act g.right⁻¹ (act g.right x) := congrArg _ (hg x hx).1.symm
        _ = _ := by rw [← act_mul,inv_mul_cancel,act_one]
    refine ⟨h',?_⟩
    have e : (act g.right).symm x = x :=
      (act g.right).symm_apply_eq.mpr (hg x hx).1.symm
    have h : (g*g⁻¹).left.toAdd x =
        g.left.toAdd x + g⁻¹.left.toAdd ((act g.right).symm x) :=
      lamp_mul (d:=0) (g,1) (g⁻¹,1) x
    rw [mul_inv_cancel,e,(hg x hx).2,zero_add] at h
    exact h.symm

/-- The periodized interval group already realizes any prescribed common
order type of circle tuples with matching occurrences of the origin. -/
theorem circle_interpolate {I : Type} [Fintype I] (x y : I → CX)
    (h0 : ∀ i, 0 < (x i).val ↔ 0 < (y i).val)
    (h : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    ∃ f : F, ∀ i, act (periodize f) (x i) = y i := by
  classical
  let J := {i : I // 0 < (x i).val}
  let a (j : J) : Points := ⟨(x j.val).val,j.property,(x j.val).property.2⟩
  let b (j : J) : Points := ⟨(y j.val).val,(h0 _).mp j.property,(y j.val).property.2⟩
  obtain ⟨f,hf⟩ := DyadicAction.interpolate a b (fun i j => h i.val j.val)
  refine ⟨f,fun i => ?_⟩
  have e : f.val (x i).val = (y i).val := by
    by_cases hi : 0 < (x i).val
    · exact congrArg Subtype.val (hf ⟨i,hi⟩)
    · have ex := le_antisymm (le_of_not_gt hi) (x i).property.1
      have ey := le_antisymm (le_of_not_gt (mt (h0 i).mpr hi)) (y i).property.1
      rw [ex,ey,fixes_zero]
  change pt ((periodize f).val (x i).val) = y i
  rw [periodize_apply _ _ (x i).property.1 (x i).property.2.le,e,pt_val]

/-- Finitely many tuple orbits in each arity for the dyadic circle. -/
theorem circle_oligo : ∀ n : ℕ,
    Few (fun x y : Fin n → CX => ∃ t : T, ∀ i, act t (x i) = y i) := by
  classical
  intro n
  let code (x : Fin n → CX) :=
    (fun i => decide (0 < (x i).val),fun i j => decide (x i ≤ x j))
  let e := Fintype.equivFin ((Fin n → Bool) × (Fin n → Fin n → Bool))
  refine ⟨_,fun x => e (code x),fun x y he => ?_⟩
  have hcode := e.injective he
  obtain ⟨f,hf⟩ := circle_interpolate x y (by
    intro i
    simpa [code] using congrFun (congrArg Prod.fst hcode) i) (by
    intro i j
    simpa [code] using congrFun (congrFun (congrArg Prod.snd hcode) i) j)
  exact ⟨periodize f,hf⟩

namespace PermLamps
/-- Permutation action with no assumption of an invariant linear order. -/
structure Data (J Y : Type) [Group J] where
  go : J → Y ≃ Y
  unit : ∀ x, go 1 x = x
  comp : ∀ g h x, go (g*h) x = go g (go h x)

variable {Y J : Type} [Group J]
def gauges (A : Data J Y) : J →* MulAut (Multiplicative (Y →₀ ℤ)) where
  toFun g := AddEquiv.toMultiplicative (Finsupp.domCongr (A.go g))
  map_one' := by
    have h : (A.go 1) = Equiv.refl Y := Equiv.ext A.unit
    rw [h, Finsupp.domCongr_refl]
    rfl
  map_mul' g k := by
    have h : (A.go (g*k)) = (A.go k).trans (A.go g) :=
      Equiv.ext (A.comp g k)
    rw [h, ← Finsupp.domCongr_trans]
    rfl

/-- The restricted permutational wreath product with infinite cyclic lamps. -/
abbrev Wreath (A : Data J Y) := Multiplicative (Y →₀ ℤ) ⋊[gauges A] J

private theorem gauges_apply (A : Data J Y) (g h : Wreath A) (x : Y) :
    (g*h).left.toAdd x = g.left.toAdd x + h.left.toAdd ((A.go g.right).symm x) := by
  change g.left.toAdd x + Finsupp.domCongr (A.go g.right) h.left.toAdd x = _
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
/-- The pointwise stabilizer of a finite set of sites in the permutation action. -/
def keep (A : Data J Y) (s : Finset Y) : Subgroup J where
  carrier := {g | ∀ x ∈ s, A.go g x = x}
  one_mem' x _ := A.unit x
  mul_mem' {g h} hg hh x hx := by rw [A.comp,hh x hx,hg x hx]
  inv_mem' {g} hg x hx := by
    calc
      _ = A.go g⁻¹ (A.go g x) := congrArg _ (hg x hx).symm
      _ = _ := by rw [← A.comp,inv_mul_cancel,A.unit]

/-- Lamps vanishing on a finite set, together with its pointwise stabilizer. -/
def marked (A : Data J Y) (s : Finset Y) : Subgroup (Wreath A) where
  carrier := {g | ∀ x ∈ s, A.go g.right x = x ∧ g.left.toAdd x = 0}
  one_mem' := fun x _ => ⟨A.unit x,rfl⟩
  mul_mem' {g h} hg hh := by
    intro x hx
    change A.go (g.right * h.right) x = x ∧ (g*h).left.toAdd x = 0
    rw [A.comp,(hh x hx).1,(hg x hx).1]
    have e : (A.go g.right).symm x = x :=
      (A.go g.right).symm_apply_eq.mpr (hg x hx).1.symm
    rw [show (g*h).left.toAdd x = _ from gauges_apply A g h x]
    change x = x ∧ g.left.toAdd x + h.left.toAdd ((A.go g.right).symm x) = 0
    rw [e,(hg x hx).2,(hh x hx).2,add_zero]
    exact ⟨rfl,rfl⟩
  inv_mem' {g} hg := by
    intro x hx
    have h' : A.go g.right⁻¹ x = x := by
      calc
        _ = A.go g.right⁻¹ (A.go g.right x) := congrArg _ (hg x hx).1.symm
        _ = _ := by rw [← A.comp,inv_mul_cancel,A.unit]
    refine ⟨h',?_⟩
    have e : (A.go g.right).symm x = x :=
      (A.go g.right).symm_apply_eq.mpr (hg x hx).1.symm
    have h : (g*g⁻¹).left.toAdd x =
        g.left.toAdd x + g⁻¹.left.toAdd ((A.go g.right).symm x) :=
      gauges_apply A g g⁻¹ x
    rw [mul_inv_cancel,e,(hg x hx).2,zero_add] at h
    exact h.symm

section Lamps
variable (A : Data J Y) (s : Finset Y)
private abbrev Outside (s : Finset Y) := {x : Y // x ∉ s}

private def lampGraph : GraphAction (keep A s) (Outside s) where
  edge x y := x ≠ y
  sym _ _ := Ne.symm
  irr _ h := h rfl
  act g x := ⟨A.go g.val x.val,fun hx => x.property (by
    have he : A.go g.val x.val = x.val := (A.go g.val).injective (g.property _ hx)
    rwa [he] at hx)⟩
  one x := Subtype.ext (A.unit _)
  mul g h x := Subtype.ext (A.comp _ _ _)
  preserve g _ _ h e := h (Subtype.ext ((A.go g.val).injective (congrArg Subtype.val e)))

private theorem lampOrbits (hp : ∀ n : ℕ, Few (fun x y : Fin n → Y => ∃ t : J, ∀ i, A.go t (x i) = y i)) (m : ℕ) :
    OrbitTest (lampGraph A s) ⊤ m := by
  intro n _
  obtain ⟨k,c,hc⟩ := hp (s.card+n)
  let f : Fin s.card → Y := fun i => (s.equivFin.symm i).val
  let e (a : Cliques (lampGraph A s) n) := Fin.append f (fun i => (a.val i).val)
  refine ⟨k,fun a => c (e a),fun a b hab => ?_⟩
  obtain ⟨u,he⟩ := hc (e a) (e b) hab
  have hu : u ∈ keep A s := by
    intro x hx
    have h := he (Fin.castAdd n (s.equivFin ⟨x,hx⟩))
    simpa [e,f] using h
  refine ⟨⟨u,hu⟩,trivial,fun i => Subtype.ext ?_⟩
  change A.go u (a.val i).val = (b.val i).val
  simpa [e] using he (Fin.natAdd s.card i)

private theorem lampStabs (hf : ∀ t, AllF (keep A t)) (n : ℕ) (a : Fin n → Outside s) :
    AllF (pointFix (lampGraph A s) ⊤ a) := by
  classical
  let t := s ∪ univ.image (fun i => (a i).val)
  have hle : keep A t ≤ keep A s := fun _ hg x hx => hg x (mem_union_left _ hx)
  have he : pointFix (lampGraph A s) ⊤ a =
      (keep A t).subgroupOf (keep A s) := by
    ext g
    constructor
    · rintro ⟨_,h⟩ x hx
      rcases mem_union.mp hx with hx|hx
      · exact g.property x hx
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact congrArg Subtype.val (h i)
    · intro h
      change g.val ∈ keep A t at h
      exact ⟨trivial,fun i => Subtype.ext (h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))⟩
  rw [he]
  exact fun m => typeF_equiv (Subgroup.subgroupOfEquivOfLe hle).symm (hf t m)

private theorem lampComm (g h : RAAG (lampGraph A s)) : g * h = h * g := by
  let L := lampGraph A s
  have hh (x : Outside s) : letter L x ∈ Subgroup.center (RAAG L) := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply (Subgroup.mem_centralizer_singleton_iff.mp
      (PresentedGroup.generated_by (relations L) (Subgroup.centralizer {letter L x}) ?_ a)).eq
    intro y
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    by_cases he : y = x
    · subst y;exact Commute.refl _
    have hxy := mul_inv_eq_one.mp (commute_letter L (a:=y) (b:=x) he)
    exact mul_inv_eq_iff_eq_mul.mp hxy
  exact Subgroup.mem_center_iff.mp (PresentedGroup.generated_by (relations L) _ hh h) g

private def lampMap : RAAG (lampGraph A s) →* Multiplicative (Y →₀ ℤ) :=
  PresentedGroup.toGroup (f:=fun x : Outside s => Multiplicative.ofAdd (Finsupp.single x.val (1 : ℤ))) (by
    rintro _ ⟨a,b,_,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    rw [mul_comm (Multiplicative.ofAdd (Finsupp.single a.val (1 : ℤ))) _,mul_inv_cancel_right,
      mul_inv_cancel])

private theorem lampLetter (x : Outside s) :
    lampMap A s (letter (lampGraph A s) x) = Multiplicative.ofAdd (Finsupp.single x.val 1) :=
  PresentedGroup.toGroup.of _

private theorem lampInjective : Injective (lampMap A s) := by
  classical
  let L := lampGraph A s
  let : CommGroup (RAAG L) := { (inferInstance : Group (RAAG L)) with mul_comm := lampComm A s }
  let F (x : Y) : ℤ →+ Additive (RAAG L) := if h : x ∉ s then
    AddMonoidHom.mk' (fun a : ℤ => Additive.ofMul (letter L ⟨x,h⟩ ^ a))
      (fun a b => congrArg Additive.ofMul (zpow_add _ a b)) else 0
  let f := AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom F)
  have he : f.comp (lampMap A s) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    change f (lampMap A s (letter (lampGraph A s) x)) = letter L x
    rw [lampLetter]
    change ((Finsupp.liftAddHom F) (Finsupp.single x.val 1)).toMul = _
    rw [Finsupp.liftAddHom_apply_single]
    unfold F
    rw [dite_eq_left x.property]
    exact zpow_one (letter L x)
  exact LeftInverse.injective (g:=f) (fun g => DFunLike.congr_fun he g)

private theorem lampRange (u : Y →₀ ℤ) :
    (∀ x ∈ s, u x = 0) ↔ ∃ a, lampMap A s a = Multiplicative.ofAdd u := by
  classical
  let L := lampGraph A s
  constructor
  · induction u using Finsupp.induction with
    | zero => exact fun _ => ⟨1,map_one _⟩
    | single_add x b v hx hb ih =>
      intro he
      have hxs : x ∉ s := by
        intro h
        have hh := he x h
        rw [add_apply,Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp hx,add_zero] at hh
        exact hb hh
      obtain ⟨a,ha⟩ := ih (by
        intro y hy
        have hh := he y hy
        have ne : y ≠ x := fun e => hxs (e ▸ hy)
        rwa [add_apply,Finsupp.single_eq_of_ne ne,zero_add] at hh)
      refine ⟨letter L ⟨x,hxs⟩ ^ b * a,?_⟩
      rw [map_mul,map_zpow,ha,lampLetter]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul,toAdd_zpow]
      change b • Finsupp.single x (1 : ℤ) + v = Finsupp.single x b + v
      congr 1
      ext y
      simp only [smul_apply, Finsupp.single_apply]
      split <;> simp
  · rintro ⟨a,ha⟩ x hx
    let f : Multiplicative (Y →₀ ℤ) →* Multiplicative ℤ :=
      MonoidHom.mk' (fun v => Multiplicative.ofAdd (v.toAdd x)) (fun _ _ => rfl)
    have he : f.comp (lampMap A s) = 1 := by
      apply PresentedGroup.ext
      intro y
      change f (lampMap A s (letter L y)) = 1
      rw [lampLetter]
      exact congrArg Multiplicative.ofAdd
        (Finsupp.single_eq_of_ne (a:=y.val) (a':=x) (b:=(1:ℤ)) (fun e => y.property (e ▸ hx)))
    have he' : f (lampMap A s a) = 1 := DFunLike.congr_fun he a
    rw [ha] at he'
    exact congrArg Multiplicative.toAdd he'

private theorem lampTransport (g : keep A s) (a : RAAG (lampGraph A s)) :
    lampMap A s (artinAction (lampGraph A s) g a) = gauges A g.val (lampMap A s a) := by
  let L := lampGraph A s
  have e : (lampMap A s).comp (permute L g) = (gauges A g.val).toMonoidHom.comp (lampMap A s) := by
    apply PresentedGroup.ext
    intro x
    change lampMap A s (permute L g (letter L x)) = gauges A g.val (lampMap A s (letter L x))
    rw [perm_letter,lampLetter,lampLetter]
    apply congrArg Multiplicative.ofAdd
    change Finsupp.single (A.go g.val x.val) 1 =
      Finsupp.domCongr (A.go g.val) (Finsupp.single x.val 1)
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
  exact DFunLike.congr_fun e a

private def lampEmbedding : ProductGroup (lampGraph A s) →* marked A s where
  toFun g := ⟨⟨lampMap A s g.left,g.right.val⟩,fun x hx =>
      ⟨g.right.property x hx,(lampRange A s _).mpr ⟨g.left,rfl⟩ x hx⟩⟩
  map_one' := Subtype.ext (SemidirectProduct.ext (map_one (lampMap A s)) rfl)
  map_mul' g h := by
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    change lampMap A s (g.left * artinAction (lampGraph A s) g.right h.left) =
      lampMap A s g.left * gauges A g.right.val (lampMap A s h.left)
    rw [map_mul,lampTransport]

private def lampEquiv : ProductGroup (lampGraph A s) ≃* marked A s :=
  MulEquiv.ofBijective (lampEmbedding A s) (by
    constructor
    · intro g h he
      apply SemidirectProduct.ext
      · exact lampInjective A s (congrArg (fun b : marked A s => b.val.left) he)
      · exact Subtype.ext (congrArg (fun b : marked A s => b.val.right) he)
    · intro k
      obtain ⟨a,ha⟩ := (lampRange A s k.val.left.toAdd).mp (fun x hx => (k.property x hx).2)
      exact ⟨⟨a,⟨k.val.right,fun x hx => (k.property x hx).1⟩⟩,
        Subtype.ext (SemidirectProduct.ext ha rfl)⟩)

/-- The marked wreath product inherits finiteness in every degree from
pointwise stabilizers of finite sets and the graph-wreath criterion. -/
theorem marked_all
    (hp : ∀ n : ℕ, Few (fun x y : Fin n → Y => ∃ t : J, ∀ i, A.go t (x i) = y i))
    (hf : ∀ t, AllF (keep A t)) (km : GraphWreathInput) : AllF (marked A s) := by
  intro m
  have h := (km _ _ (lampGraph A s) (lampStabs A s hf) m).mpr (lampOrbits A s hp m)
  exact typeF_equiv (lampEquiv A s) h

/-- In particular the unrestricted set of lamp sites gives a wreath product
of type F in every degree. -/
theorem wreath_all
    (hp : ∀ n : ℕ, Few (fun x y : Fin n → Y => ∃ t : J, ∀ i, A.go t (x i) = y i))
    (hf : ∀ t, AllF (keep A t)) (km : GraphWreathInput) : AllF (Wreath A) := by
  have h := marked_all A ∅ hp hf km
  have he : marked A ∅ = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro g x hx
    exact False.elim (notMem_empty x hx)
  rw [he] at h
  exact fun m => typeF_equiv Subgroup.topEquiv (h m)

end Lamps
end PermLamps

/-- Circle version of the finite-set wreath result, with the lifted stabilizer. -/
theorem mark_all (s : Finset CX)
    (hp : ∀ n : ℕ, Few (fun x y : Fin n → CX => ∃ t : T, ∀ i, act t (x i) = y i))
    (hf : ∀ t : Finset CX, AllF (circleKeep t)) (km : GraphWreathInput) :
    AllF (mark s) :=
  PermLamps.marked_all ⟨act,act_one,act_mul⟩ s hp hf km

theorem lamps_all
    (hp : ∀ n : ℕ, Few (fun x y : Fin n → CX => ∃ t : T, ∀ i, act t (x i) = y i))
    (hf : ∀ t : Finset CX, AllF (circleKeep t)) (km : GraphWreathInput) :
    AllF Lamps :=
  PermLamps.wreath_all ⟨act,act_one,act_mul⟩ hp hf km

section CircleStabilizers

/-- A vertex involves its cut as well as its two absolute endpoints. -/
private def allMarks (a : Fin n → Vertex d) : Finset CX :=
  circleMarks a ∪ univ.image (fun i => (a i).1)

private abbrev CFix (D₀ : AddSubgroup (Vec d)) (a : Fin n → Vertex d) :=
  pointFix (circleGraph d) (circleOver D₀) a

variable (D₀ : AddSubgroup (Vec d)) (a : Fin n → Vertex d)

private theorem fixed_all_marks (g : CFix D₀ a) (x : CX) (hx : x ∈ allMarks a) :
    act g.val.1.right x = x := by
  rcases mem_union.mp hx with h|h
  · exact fixed_circle_marks a ⟨g.val,trivial,g.property.2⟩ x h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact congrArg Prod.fst (g.property.2 i)

private def cRead : CFix D₀ a →* Multiplicative ((↥(allMarks a) ⊕ Fin d) → ℤ) where
  toFun g := Multiplicative.ofAdd
    (Sum.elim (fun x => g.val.1.left.toAdd x.val) g.val.2.toAdd)
  map_one' := by
    apply congrArg Multiplicative.ofAdd
    funext i
    cases i <;> rfl
  map_mul' g h := by
    apply congrArg Multiplicative.ofAdd
    funext i
    cases i with
    | inl x =>
      change (g.val*h.val).1.left.toAdd x.val =
        g.val.1.left.toAdd x.val + h.val.1.left.toAdd x.val
      have e : (act g.val.1.right).symm x.val = x.val :=
        (act g.val.1.right).symm_apply_eq.mpr (fixed_all_marks D₀ a g x.val x.property).symm
      rw [lamp_mul,e]
    | inr j => rfl

private theorem tail_mem (i : Fin n) : point (a i).1 (a i).2.x ∈ allMarks a :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))

private theorem head_mem (i : Fin n) : point (a i).1 (a i).2.y ∈ allMarks a :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))

private def includeMark : mark (allMarks a) →* CFix D₀ a where
  toFun g := ⟨(g.val,1),D₀.zero_mem,fun i => by
    have hr := (g.property (a i).1 (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))).1
    have hx := g.property _ (tail_mem a i)
    have hy := g.property _ (head_mem a i)
    have hloc (z : Points) (hz : act g.val.right (point (a i).1 z) = point (a i).1 z) :
        localMap g.val.right (a i).1 z = z := by
      apply point_inj (a i).1
      rwa [act_point,hr] at hz
    refine Prod.ext hr (Arrow.ext rfl (hloc _ hx.1) (hloc _ hy.1) rfl ?_)
    change (a i).2.k + (g.val.left.toAdd (act g.val.right (point (a i).1 (a i).2.x)) -
      g.val.left.toAdd (act g.val.right (point (a i).1 (a i).2.y))) +
      pair (step (a i).2.c) 0 = (a i).2.k
    rw [hx.1,hy.1,hx.2,hy.2,pair_zero]
    omega⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (one_mul _).symm)

private theorem exact_mark (g : CFix D₀ a) :
    cRead D₀ a g = 1 ↔ ∃ b, includeMark D₀ a b = g := by
  constructor
  · intro h
    have hb : ∀ x ∈ allMarks a, g.val.1.left.toAdd x = 0 :=
      fun x hx => congrFun (congrArg Multiplicative.toAdd h) (Sum.inl ⟨x,hx⟩)
    have hz : g.val.2.toAdd = 0 :=
      funext (fun i => congrFun (congrArg Multiplicative.toAdd h) (Sum.inr i))
    exact ⟨⟨g.val.1,fun x hx => ⟨fixed_all_marks D₀ a g x hx,hb x hx⟩⟩,
      Subtype.ext (Prod.ext rfl (congrArg Multiplicative.ofAdd hz.symm))⟩
  · rintro ⟨b,rfl⟩
    apply congrArg Multiplicative.ofAdd
    funext i
    cases i with
    | inl x => exact (b.property _ x.property).2
    | inr j => rfl

/-- The evaluation on marked lamps and translation coordinates admits
central representatives. Keep only those lamps and discard the lift. -/
private theorem central_mark (g : CFix D₀ a) :
    ∃ b, cRead D₀ a b = cRead D₀ a g ∧ ∀ t, Commute b t := by
  let u := Finsupp.filter (fun x => x ∈ allMarks a) g.val.1.left.toAdd
  have hu (x : CX) (h : x ∈ allMarks a) : u x = g.val.1.left.toAdd x :=
    Finsupp.filter_apply_pos _ _ h
  let b : ActorsC d := (⟨Multiplicative.ofAdd u,1⟩,g.val.2)
  have hb : b ∈ CFix D₀ a := by
    refine ⟨g.property.1,fun i => ?_⟩
    refine Prod.ext (act_one _) (Arrow.ext rfl (local_one _ _) (local_one _ _) rfl ?_)
    change (a i).2.k + (u (act 1 (point (a i).1 (a i).2.x)) -
      u (act 1 (point (a i).1 (a i).2.y))) + pair (step (a i).2.c) g.val.2.toAdd = _
    rw [act_one,act_one,hu _ (tail_mem a i),hu _ (head_mem a i),
      ← fixed_all_marks D₀ a g _ (tail_mem a i), ← fixed_all_marks D₀ a g _ (head_mem a i)]
    exact congrArg (fun v : Vertex d => v.2.k) (g.property.2 i)
  refine ⟨⟨b,hb⟩,?_,?_⟩
  · apply congrArg Multiplicative.ofAdd
    funext i
    cases i with
    | inl x => exact hu x x.property
    | inr j => rfl
  intro t
  have ht : gaugeAction t.val.1.right (Multiplicative.ofAdd u) = Multiplicative.ofAdd u := by
    apply congrArg Multiplicative.ofAdd
    apply Finsupp.ext
    intro x
    change Finsupp.domCongr (act t.val.1.right) u x = u x
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
    let e := act t.val.1.right
    change u (e.symm x) = u x
    by_cases hx : x ∈ allMarks a
    · rw [e.symm_apply_eq.mpr (fixed_all_marks D₀ a t x hx).symm]
    · have hh : e.symm x ∉ allMarks a := by
        intro h
        have he : e (e.symm x) = e.symm x := fixed_all_marks D₀ a t _ h
        rw [e.apply_symm_apply] at he
        exact hx (he.symm ▸ h)
      exact (Finsupp.filter_apply_neg _ _ hh).trans (Finsupp.filter_apply_neg _ _ hx).symm
  apply Subtype.ext
  apply Prod.ext _ (mul_comm g.val.2 t.val.2)
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd u * gaugeAction 1 t.val.1.left =
      t.val.1.left * gaugeAction t.val.1.right (Multiplicative.ofAdd u)
    rw [ht,map_one]
    exact mul_comm _ _
  · exact (one_mul _).trans (mul_one _).symm

/-- Pointwise stabilizers of arbitrary finite vertex tuples are of type
F in all degrees, for every subgroup of the translation lattice, under
the graph criterion and the marked lamp hypothesis. -/
theorem circle_stabilizers_over (km : GraphWreathInput) (hm : ∀ s, AllF (mark s))
    (D₀ : AddSubgroup (Vec d)) (a : Fin n → Vertex d) :
    AllF (pointFix (circleGraph d) (circleOver D₀) a) := by
  apply manySteps (artin_criterion km) (hm (allMarks a)) univ
    (includeMark D₀ a) (cRead D₀ a)
    (fun _ _ e => Subtype.ext (congrArg (fun g : CFix D₀ a => g.val.1) e))
    (central_mark D₀ a)
  intro g
  rw [←exact_mark]
  simp only [mem_univ,forall_const]
  constructor
  · intro he
    exact congrArg Multiplicative.ofAdd
      (funext he : (cRead D₀ a g).toAdd = (0 : (↥(allMarks a) ⊕ Fin d) → ℤ))
  · intro he
    rw [he]
    intro i
    rfl

theorem circle_stabilizers (km : GraphWreathInput) (hm : ∀ s, AllF (mark s))
    (a : Fin n → Vertex d) : AllF (pointFix (circleGraph d) ⊤ a) := by
  have he : (⊤ : Subgroup (ActorsC d)) = circleOver ⊤ := by
    ext
    exact iff_of_true trivial trivial
  rw [he]
  exact circle_stabilizers_over km hm ⊤ a

end CircleStabilizers

/-- The lattice threshold for the moving cut before adjoining the holonomy
group. The same two hypotheses suffice for every translation subgroup. -/
theorem circle_lattice_threshold (km : GraphWreathInput) (hm : ∀ s, AllF (mark s))
    (hd : 0 < d) (D₀ : AddSubgroup (Vec d)) (m : ℕ) :
    TypeF (preimageGroup (circleGraph d) (circleOver D₀)) m ↔ Avoids D₀ m :=
  (restricted_criterion _ _ km (fun _ a => circle_stabilizers_over km hm D₀ a) m).trans
    (circle_threshold hd D₀ m)

/-- Adjoining the free abelian translation subgroup preserves finiteness
in every degree. The proof uses three central extensions. -/
theorem all_lattice (km : GraphWreathInput) {J : Type} [Group J] (h : AllF J) :
    AllF (J × hol.ker) := by
  obtain ⟨e⟩ := hol_ker_equiv
  let M := Multiplicative (Fin 3 → ℤ)
  have hM : AllF (J × M) := by
    apply manySteps (artin_criterion km) h univ (MonoidHom.inl J M) (MonoidHom.snd J M)
    · exact fun _ _ hxy => congrArg Prod.fst hxy
    · intro a
      exact ⟨(1,a.2), rfl, fun t =>
        Prod.ext ((one_mul t.1).trans (mul_one t.1).symm) (mul_comm _ _)⟩
    · intro a
      constructor
      · intro hzero
        refine ⟨a.1,Prod.ext rfl ?_⟩
        apply Multiplicative.toAdd.injective
        funext i
        exact (hzero i (mem_univ i)).symm
      · rintro ⟨x,rfl⟩ i _
        rfl
  exact fun m => typeF_equiv ((MulEquiv.refl J).prodCongr e.symm) (hM m)

/-- The extra translation factor acts trivially on every ordered tuple. -/
def expanded_fix_equiv (L : GraphAction H V) (a : Fin n → V) :
    pointFix L ⊤ a × hol.ker ≃* pointFix (expanded L) ⊤ a where
  toFun g := ⟨(g.1.val,g.2),trivial,g.1.property.2⟩
  invFun g := (⟨g.val.1,trivial,g.property.2⟩,g.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem expanded_fix_all (L : GraphAction H V) (km : GraphWreathInput)
    (hf : ∀ n, ∀ a : Fin n → V, AllF (pointFix L ⊤ a)) :
    ∀ n, ∀ a : Fin n → V, AllF (pointFix (expanded L) ⊤ a) :=
  fun n a m => typeF_equiv (expanded_fix_equiv L a) (all_lattice km (hf n a) m)

theorem expanded_orbits (L : GraphAction H V) (ho : OrbitTest L ⊤ m) :
    OrbitTest (expanded L) ⊤ m := by
  intro n hn
  obtain ⟨k,f,hf⟩ := ho n hn
  refine ⟨k,f,fun a b hab => ?_⟩
  obtain ⟨g,_,hg⟩ := hf a b hab
  exact ⟨(g,1),trivial,hg⟩

/-- The direction of finite-index invariance used for the positive
inclusion of the homotopical Sigma invariant. -/
def SigmaIndexInput : Prop :=
  ∀ (J K : Type) [Group J] [Group K] (ι : J →* K),
    Injective ι → ι.range.index ≠ 0 → AllF K →
    ∀ (χ : K → ℝ), RealCharacter K χ → ∀ m,
      InSigma J (fun j => χ (ι j)) m → InSigma K χ m

/-- Lift central witnesses to the extra translation factor. -/
theorem expanded_sigma_positive (hd : 0 < d) (km : GraphWreathInput)
    (ca : CentralActionInput)
    (fixAll : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix (circleGraph d) ⊤ a))
    (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ)
    (h : ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v) :
    InSigma (ProductGroup (expanded (circleGraph d))) (fun g => evalR w g.right.1.2.toAdd) m := by
  let L := circleGraph d
  have hf := expanded_fix_all L km fixAll
  have ho (k : ℕ) := expanded_orbits L (circle_orbits hd k)
  have hall : AllF (ProductGroup (expanded L)) :=
    fun k => (km _ _ (expanded L) hf k).mpr (ho k)
  have hc : RealCharacter (ActorsC d × hol.ker) (fun g => evalR w g.1.2.toAdd) := by
    obtain ⟨hadd,x,hx⟩ := circle_character w hw
    exact ⟨fun g k => hadd g.1 k.1, (x,1), hx⟩
  apply ca _ _ (expanded L) _ m hall hc (ho m) hf
  intro n hn a
  obtain ⟨b,hcent,hpos⟩ := (circle_central_rays hd w hw m).mpr h n hn a
  let e := expanded_fix_equiv L a.val
  refine ⟨e (b,1),hpos.ne',?_⟩
  intro t
  obtain ⟨u,rfl⟩ := e.surjective t
  have hu : Commute (b, (1 : hol.ker)) u :=
    Prod.ext (hcent u.1).eq ((one_mul _).trans (mul_one _).symm)
  exact hu.map e

/-- The finite-index transfer sends the positive inclusion for the graph
semidirect product to the full circle group. -/
theorem sigma_positive (hd : 0 < d) (km : GraphWreathInput) (ca : CentralActionInput)
    (si : SigmaIndexInput)
    (fixAll : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix (circleGraph d) ⊤ a))
    (hall : AllF (G d)) (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ)
    (h : ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v) :
    InSigma (G d) (pull w) m := by
  apply si _ _ (includeExpanded (circleGraph d) (symmetry d))
    (includeExpanded_injective _ _) (by rw [includeExpanded_index]; decide)
    hall (pull w) (pull_real w hw) m
  exact expanded_sigma_positive hd km ca fixAll w hw m h

/-- Type F in a fixed degree passes from a finite-index subgroup to
its ambient group. -/
def FIndexInput : Prop :=
  ∀ (J K : Type) [Group J] [Group K] (ι : J →* K), Injective ι → ι.range.index ≠ 0 →
    ∀ m, TypeF J m → TypeF K m

/-- The subgroup of the final extension lying over a translation lattice. -/
def overG (D₀ : AddSubgroup (Vec d)) : Subgroup (G d) :=
  D₀.toSubgroup.comap (project d)

theorem overG_top (d : ℕ) : overG (⊤ : AddSubgroup (Vec d)) = ⊤ := by
  ext; exact iff_of_true trivial trivial

theorem overG_perp (v : Vec d) : overG (perp v) = (integral v).ker := by
  ext; rfl

/-- Restrict the holonomy map to the chosen translation lattice. -/
private def restrictedHol (D₀ : AddSubgroup (Vec d)) : overG D₀ →* HQ :=
  (extensionHol (circleGraph d) (symmetry d)).comp (overG D₀).subtype

private def forgetLattice (D₀ : AddSubgroup (Vec d)) :
    ProductGroup (expanded (onSubgroup (circleGraph d) (circleOver D₀))) →*
    ProductGroup (expanded (circleGraph d)) where
  toFun g := ⟨g.left,g.right.1.val,g.right.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def includeLattice (D₀ : AddSubgroup (Vec d)) :
    ProductGroup (expanded (onSubgroup (circleGraph d) (circleOver D₀))) →* G d :=
  (includeExpanded (circleGraph d) (symmetry d)).comp (forgetLattice D₀)

/-- First restrict the action to the sublattice, then adjoin the
trivially acting translation subgroup of the affine factor. -/
private def restrictedHolEquiv (D₀ : AddSubgroup (Vec d)) :
    ProductGroup (expanded (onSubgroup (circleGraph d) (circleOver D₀))) ≃*
      (restrictedHol D₀).ker where
  toFun g := ⟨⟨includeLattice D₀ g,g.right.1.property⟩,g.right.2.property⟩
  invFun g := ⟨g.val.val.left.left,⟨g.val.val.left.right,g.val.property⟩,
    ⟨g.val.val.right,g.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul (includeLattice D₀) g h

private theorem restrictedHol_index (D₀ : AddSubgroup (Vec d)) :
    (restrictedHol D₀).ker.subtype.range.index ≠ 0 := by
  rw [Subgroup.range_subtype,Subgroup.index_ker]
  exact Nat.card_pos.ne'

/-- Avoidance gives the required type F conclusion over every lattice.
The extra factor is accounted for in the expanded graph action. -/
theorem circle_typeF (hd : 0 < d) (km : GraphWreathInput) (fi : FIndexInput)
    (D₀ : AddSubgroup (Vec d))
    (fixAll : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix (circleGraph d) (circleOver D₀) a))
    (m : ℕ) (ha : Avoids D₀ m) : TypeF (overG D₀) m := by
  let L := onSubgroup (circleGraph d) (circleOver D₀)
  have hs : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix L ⊤ a) := by
    intro n a k
    obtain ⟨e⟩ := restrictStab (circleGraph d) (circleOver D₀) a
    exact typeF_equiv e.symm (fixAll n a k)
  have ho : OrbitTest L ⊤ m :=
    (restrictOrbits _ _ m).mpr ((circle_threshold hd D₀ m).mpr ha)
  have ht : TypeF (ProductGroup (expanded L)) m :=
    (km _ _ _ (expanded_fix_all L km hs) m).mpr (expanded_orbits L ho)
  exact fi _ _ (restrictedHol D₀).ker.subtype (Subgroup.subtype_injective _)
    (restrictedHol_index D₀) m (typeF_equiv (restrictedHolEquiv D₀) ht)

/-- All degrees for the full extension. -/
theorem G_all (hd : 0 < d) (km : GraphWreathInput) (fi : FIndexInput)
    (fixAll : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix (circleGraph d) ⊤ a)) :
    AllF (G d) := by
  have e : (⊤ : Subgroup (ActorsC d)) = circleOver ⊤ := by
    ext; exact iff_of_true trivial trivial
  rw [e] at fixAll
  intro m
  have ha := (circle_threshold hd ⊤ m).mp (by rw [← e];exact circle_orbits hd m)
  have h := circle_typeF hd km fi ⊤ fixAll m ha
  rw [overG_top] at h
  exact typeF_equiv Subgroup.topEquiv h

/-- Every primitive kernel has type F strictly below its weight. -/
theorem integral_typeF (hd : 0 < d) (km : GraphWreathInput) (fi : FIndexInput)
    (v : Vec d) (hv : Primitive v)
    (fixAll : ∀ n, ∀ a : Fin n → Vertex d,
      AllF (pointFix (circleGraph d) (circleOver (perp v)) a))
    (m : ℕ) (hm : m < weight v) : TypeF (integral v).ker m := by
  let : Infinite Points := infinite_points
  rw [← overG_perp]
  exact circle_typeF hd km fi (perp v) fixAll m
    ((orbit_threshold oligo (perp v) m).mp ((primitive_threshold oligo hv m).mpr hm))

section ArbitraryLattices
open Resolution

/-- Each nonzero covector annihilating the chosen translation lattice gives
an infinite sequence of independent classes on the holonomy kernel. -/
private theorem expanded_lattice_classes (D₀ : AddSubgroup (Vec d)) (v : Vec d)
    (hv : v ≠ 0) (hD : ∀ z ∈ D₀, pair v z = 0) (R : Type) [CommRing R] :
    Bar.IndependentClasses
      ((((QuotientGroup.mk' D₀.toSubgroup).comp (project d)).comp
        (includeExpanded (circleGraph d) (symmetry d))).ker) R (weight v) := by
  let L := expanded (circleGraph d)
  let π : ActorsC d × hol.ker →* Multiplicative (Vec d) :=
    (MonoidHom.snd _ _).comp (MonoidHom.fst _ _)
  let K := ((QuotientGroup.mk' D₀.toSubgroup).comp π).ker
  let χ : ActorsC d × hol.ker →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (pair v (π g).toAdd)
      map_one' := congrArg Multiplicative.ofAdd (pair_zero v)
      map_mul' := by
        intro g h
        rw [map_mul,toAdd_mul]
        simp [pair,mul_add,sum_add_distrib] }
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  change v k ≠ 0 at hk
  obtain ⟨a,hs,hfix⟩ := circle_clique v k hk rfl
  let lift (i : ℕ) : ActorsC d × hol.ker :=
    ((1,Multiplicative.ofAdd ((i : ℤ) • step (k,false))),1)
  have hl (i : ℕ) : (χ (lift i)).toAdd = v k * (i : ℤ) := by
    change pair v ((i : ℤ) • step (k,false)) = _
    rw [pair_zsmul,basis_pair]
  let vs (i : ℕ) : Cliques L (weight v) :=
    ⟨fun j => L.act (lift i) (a.val j),fun j k e => L.preserve _ _ _ (a.property j k e)⟩
  refine Bar.orbit_classes L K R _ (weight_pos v hv).ne' tailBefore tail_asymm
    (fun g _ => tail_preserved g.1) vs
    (fun i j k h => tail_preserved _ _ _ (hs j k h)) ?_
  rintro i j ⟨g,hg,hij⟩
  have hg' : χ g = 1 := by
    have hq : π g ∈ D₀.toSubgroup := (QuotientGroup.eq_one_iff (π g)).mp hg
    exact congrArg Multiplicative.ofAdd (hD (π g).toAdd hq)
  have he : χ ((lift j)⁻¹ * (g * lift i)) = 1 := by
    apply congrArg Multiplicative.ofAdd
    apply hfix ((lift j)⁻¹ * (g * lift i)).1
    intro u
    have he' : L.act g (L.act (lift i) (a.val u)) = L.act (lift j) (a.val u) := hij u
    change L.act ((lift j)⁻¹ * (g * lift i)) (a.val u) = a.val u
    rw [L.mul,L.mul,he',← L.mul,inv_mul_cancel,L.one]
  rw [map_mul,map_mul,map_inv,hg',one_mul,inv_mul_eq_one] at he
  have h := congrArg Multiplicative.toAdd he
  rw [hl,hl] at h
  exact_mod_cast (mul_left_cancel₀ hk h).symm

/-- A translation subgroup with a nonzero annihilator of weight at most m
fails type FP in degree m over every nonzero commutative coefficient ring. -/
theorem overG_not_fp (D₀ : AddSubgroup (Vec d)) (m : ℕ) (ha : ¬ Avoids D₀ m)
    (R : Type) [CommRing R] [Nontrivial R] : ¬ TypeFP (overG D₀) R m := by
  intro h
  apply ha
  intro v hv hm
  by_contra hno
  have hD : ∀ z ∈ D₀, pair v z = 0 := by
    intro z hz
    by_contra hn
    exact hno ⟨z,hz,hn⟩
  let χ := (QuotientGroup.mk' D₀.toSubgroup).comp (project d)
  have he : overG D₀ = χ.ker := by
    ext g
    exact (QuotientGroup.eq_one_iff (N := D₀.toSubgroup) (project d g)).symm
  rw [he] at h
  obtain ⟨r,_,hr⟩ := includeExpanded_transversal (circleGraph d) (symmetry d)
  let t : HQ → G d := fun i => SemidirectProduct.inr (r i)
  have ht : ∀ i, χ (t i) = 1 := fun _ => map_one (QuotientGroup.mk' D₀.toSubgroup)
  exact not_fp_of_classes (expanded_lattice_classes D₀ v hv hD R)
    (typeFP_restrict_kernel (includeExpanded (circleGraph d) (symmetry d))
      t hr χ ht (typeFP_of_le hm h))

end ArbitraryLattices

/-- Recover the coordinates of a character by evaluation on the embedded
standard generators. -/
def onBasis (χ : G d → ℝ) (i : Fin d) : ℝ :=
  χ (embed d (Multiplicative.ofAdd (step (i,false))))

theorem onBasis_pull (w : Fin d → ℝ) : onBasis (pull w) = w :=
  funext (pull_step w)

theorem pull_onBasis (χ : G d → ℝ) (hc : RealCharacter _ χ) : pull (onBasis χ) = χ := by
  obtain ⟨w,⟨_,rfl⟩,_⟩ := (character_sphere χ).mp hc
  rw [onBasis_pull]

theorem onBasis_ne_zero (χ : G d → ℝ) (hc : RealCharacter _ χ) : onBasis χ ≠ 0 := by
  apply (pull_iff _).mp
  rwa [pull_onBasis χ hc]

theorem continuous_pull (d : ℕ) : Continuous (pull (d:=d)) := by
  apply continuous_pi
  intro g
  change Continuous (fun w : Fin d → ℝ => ∑ i, w i * ((project d g).toAdd i : ℝ))
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul_const _)

theorem continuous_onBasis (d : ℕ) : Continuous (onBasis (d:=d)) :=
  continuous_pi fun i => continuous_apply (embed d (Multiplicative.ofAdd (step (i,false))))

/-- The nonzero real covectors and the nonzero characters with their
topologies of pointwise convergence are homeomorphic. -/
def characterHomeomorph (d : ℕ) :
    {w : Fin d → ℝ // w ≠ 0} ≃ₜ {χ : G d → ℝ // RealCharacter _ χ} where
  toFun w := ⟨pull w.val,pull_real _ w.property⟩
  invFun χ := ⟨onBasis χ.val,onBasis_ne_zero _ χ.property⟩
  left_inv w := Subtype.ext (onBasis_pull w.val)
  right_inv χ := Subtype.ext (pull_onBasis _ χ.property)
  continuous_toFun := ((continuous_pull d).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_onBasis d).comp continuous_subtypeVal).subtype_mk _

theorem characterHomeomorph_apply (w : {w : Fin d → ℝ // w ≠ 0}) :
    (characterHomeomorph d w).val = pull w.val := rfl

theorem characterHomeomorph_symm_apply (χ : {χ : G d → ℝ // RealCharacter _ χ}) (i : Fin d) :
    ((characterHomeomorph d).symm χ).val i =
      χ.val (embed d (Multiplicative.ofAdd (step (i,false)))) := rfl

theorem pull_scale_iff (u v : Fin d → ℝ) (t : ℝ) :
    (∀ g, pull u g = t * pull v g) ↔ ∀ i, u i = t * v i := by
  constructor
  · intro h i
    simpa only [pull_step] using h (embed d (Multiplicative.ofAdd (step (i,false))))
  · intro h g
    simp only [pull,evalR,h,mul_sum,mul_assoc]

/-- Positive scalar equivalence, without identifying antipodal points. -/
def positiveRays {I : Type} (p : (I → ℝ) → Prop) : Setoid {x // p x} where
  r x y := ∃ t : ℝ, 0 < t ∧ ∀ i, x.val i = t * y.val i
  iseqv := by
    constructor
    · exact fun x => ⟨1,one_pos,fun i => (one_mul _).symm⟩
    · rintro x y ⟨t,ht,h⟩
      exact ⟨t⁻¹,inv_pos.mpr ht,fun i => by rw [h,inv_mul_cancel_left₀ ht.ne']⟩
    · rintro x y z ⟨t,ht,h⟩ ⟨u,hu,k⟩
      exact ⟨t*u,mul_pos ht hu,fun i => by rw [h,k,mul_assoc]⟩

abbrev covectorRays (d : ℕ) := positiveRays (fun w : Fin d → ℝ => w ≠ 0)
abbrev characterRays (d : ℕ) := positiveRays (RealCharacter (G d))

theorem characterHomeomorph_ray_iff (u v : {w : Fin d → ℝ // w ≠ 0}) :
    covectorRays d u v ↔ characterRays d (characterHomeomorph d u) (characterHomeomorph d v) := by
  exact exists_congr fun t => and_congr_right fun _ => (pull_scale_iff u.val v.val t).symm

/-- The induced homeomorphism on the two spaces of positive rays, equipped
with their quotient topologies. -/
def rayHomeomorph (d : ℕ) :
    Quotient (covectorRays d) ≃ₜ Quotient (characterRays d) where
  toEquiv := Quotient.congr (characterHomeomorph d).toEquiv characterHomeomorph_ray_iff
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp (characterHomeomorph d).continuous
  continuous_invFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp (characterHomeomorph d).symm.continuous

theorem rayHomeomorph_apply (w : {w : Fin d → ℝ // w ≠ 0}) :
    rayHomeomorph d (Quotient.mk _ w) = Quotient.mk _ (characterHomeomorph d w) := rfl

/-- The standard sphere for the max norm on real coordinate space. -/
abbrev unitSphere (d : ℕ) := Metric.sphere (0 : Fin d → ℝ) 1

theorem sphere_norm (w : unitSphere d) : ‖w.val‖ = 1 := by
  have h : dist w.val 0 = 1 := w.property
  rwa [dist_zero_right] at h

def sphereInclude (w : unitSphere d) : {v : Fin d → ℝ // v ≠ 0} :=
  ⟨w.val,norm_pos_iff.mp (by rw [sphere_norm]; exact one_pos)⟩

def unitDirection (w : {v : Fin d → ℝ // v ≠ 0}) : unitSphere d :=
  ⟨‖w.val‖⁻¹ • w.val,by
    change dist _ 0 = 1
    have hn := norm_pos_iff.mpr w.property
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne']⟩

theorem unitDirection_eq (u v : {w : Fin d → ℝ // w ≠ 0})
    (h : covectorRays d u v) : unitDirection u = unitDirection v := by
  obtain ⟨t,ht,he⟩ := h
  have H : u.val = t • v.val := funext he
  apply Subtype.ext
  change ‖u.val‖⁻¹ • u.val = ‖v.val‖⁻¹ • v.val
  rw [H,norm_smul,Real.norm_of_nonneg ht.le,smul_smul,mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ ht.ne',mul_one]

theorem continuous_unitDirection (d : ℕ) : Continuous (unitDirection (d:=d)) := by
  have h : Continuous (fun w : {v : Fin d → ℝ // v ≠ 0} => w.val) := continuous_subtypeVal
  exact ((h.norm.inv₀ fun w => (norm_pos_iff.mpr w.property).ne').smul h).subtype_mk _

/-- Every positive real covector ray contains a unique unit vector, varying
continuously with the ray. -/
def covectorSphereHomeomorph (d : ℕ) : Quotient (covectorRays d) ≃ₜ unitSphere d where
  toFun := Quotient.lift unitDirection unitDirection_eq
  invFun w := Quotient.mk _ (sphereInclude w)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ w =>
      apply Quotient.sound
      exact ⟨‖w.val‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr w.property),fun i => rfl⟩
  right_inv w := by
    apply Subtype.ext
    change ‖w.val‖⁻¹ • w.val = w.val
    rw [sphere_norm,inv_one,one_smul]
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_unitDirection d
  continuous_invFun := by
    have h : Continuous (fun w : unitSphere d => w.val) := continuous_subtypeVal
    exact continuous_quotient_mk'.comp (h.subtype_mk _)

/-- The character sphere as a topological space. -/
def characterSphereHomeomorph (d : ℕ) : Quotient (characterRays d) ≃ₜ unitSphere d :=
  (rayHomeomorph d).symm.trans (covectorSphereHomeomorph d)

/-- All additive real-valued characters, now including the zero character. -/
def realCharacterSpace (d : ℕ) : Submodule ℝ (G d → ℝ) where
  carrier := {χ | ∀ g k, χ (g*k) = χ g + χ k}
  zero_mem' := fun _ _ => (zero_add _).symm
  add_mem' {x y} hx hy := by
    intro g h
    simp only [Pi.add_apply,hx g h,hy g h]
    ring
  smul_mem' t x hx := by
    intro g h
    simp only [Pi.smul_apply,hx g h,smul_add]

/-- Coordinates defined by the split lattice quotient are linear. -/
def characterLinearEquiv (d : ℕ) : (Fin d → ℝ) ≃ₗ[ℝ] realCharacterSpace d where
  toFun w := ⟨pull w,by
    intro g k
    simp [pull,evalR,toAdd_mul,mul_add,sum_add_distrib]⟩
  invFun χ := onBasis χ.val
  left_inv w := onBasis_pull w
  right_inv χ := by
    apply Subtype.ext
    change pull (onBasis χ.val) = χ.val
    obtain ⟨w,hw,_⟩ := character_coordinates χ.val χ.property
    rw [hw,onBasis_pull]
  map_add' u v := by
    apply Subtype.ext
    change pull (u+v) = pull u + pull v
    funext g
    simp [pull,evalR,add_mul,sum_add_distrib]
  map_smul' t u := by
    apply Subtype.ext
    change pull (t • u) = t • pull u
    funext g
    exact (pull_scale_iff _ _ _).mpr (fun _ => rfl) g

theorem realCharacterSpace_finrank (d : ℕ) :
    Module.finrank ℝ (realCharacterSpace d) = d := by
  rw [← (characterLinearEquiv d).finrank_eq,Module.finrank_pi,Fintype.card_fin]

/-- Nonzero rational points are dense on the real line. -/
private theorem dense_nonzero_rat :
    Dense (Set.range (fun q : ℚ => (q:ℝ)) ∩ ({0}ᶜ : Set ℝ)) := by
  have h : Dense (Set.range (fun q : ℚ => (q:ℝ))) := Rat.denseRange_cast
  exact h.inter_of_isOpen_right (dense_compl_singleton _) isOpen_compl_singleton

/-- A nonzero vector with rational coordinates belongs to a primitive
integral ray. Clear the coordinate denominators, then normalize. -/
theorem rational_ray_of_coordinates (w : Fin d → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, ∃ q : ℚ, (q:ℝ) = w i) : ∃ v : Vec d, Primitive v ∧ OnRay w v := by
  choose q eq using hq
  let b (i : Fin d) : ℤ := (q i).den
  let M : ℤ := ∏ i, b i
  let v : Vec d := fun i => (q i).num * ∏ j ∈ univ.erase i, b j
  have hm : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Int.ofNat_ne_zero.mpr (q i).den_ne_zero
  have he (i : Fin d) : w i * (M:ℝ) = (v i:ℝ) := by
    have hb : (b i:ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.ofNat_ne_zero.mpr (q i).den_ne_zero)
    have hi : w i * (b i:ℝ) = ((q i).num:ℝ) := by
      rw [←eq,Rat.cast_def]
      simp only [b, Int.cast_natCast] at hb ⊢
      exact div_mul_cancel₀ _ hb
    dsimp only [M,v]
    rw [←mul_prod_erase univ b (mem_univ i),Int.cast_mul,← mul_assoc,hi,Int.cast_mul]
  have hv : v ≠ 0 := by
    intro h
    apply hw
    funext i
    have hi := he i
    rw [h] at hi
    exact (mul_eq_zero.mp (show w i * (M:ℝ) = 0 by simpa using hi)).resolve_right
      (Int.cast_ne_zero.mpr hm)
  have hl : OnLine w v := by
    refine ⟨(M:ℝ)⁻¹,fun i => ?_⟩
    rw [←he,mul_comm (w i),inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr hm)]
  by_contra h
  exact (primitive_rays w hw (weight v)).mpr
    (fun u hu _ hru => h ⟨u,hu,hru⟩) v hv le_rfl hl

/-- Rational directions are dense in every positive dimension. -/
theorem rational_dense (hd : 0 < d) :
    Dense {w : Fin d → ℝ | ∃ v : Vec d, Primitive v ∧ OnRay w v} := by
  let q : Set ℝ := Set.range (fun r : ℚ => (r:ℝ)) ∩ {0}ᶜ
  have h : Dense (Set.univ.pi (fun _ : Fin d => q)) :=
    dense_pi _ (fun _ _ => dense_nonzero_rat)
  apply h.mono
  intro w hw
  have hh := Set.mem_univ_pi.mp hw
  refine rational_ray_of_coordinates w ?_ (fun i => (hh i).1)
  exact fun he => (hh ⟨0,hd⟩).2 (congrFun he _)

/-- In dimension at least two the irrational directions are also dense.
Independently approximate coordinate zero by an irrational and the remaining
coordinates by nonzero rationals. The first two coordinates then cannot
have rational ratio. -/
theorem irrational_dense (hd : 2 ≤ d) :
    Dense {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hba : b ≠ a := by simp [a,b]
  let cells (i : Fin d) : Set ℝ := if i = a then {x : ℝ | Irrational x}
    else Set.range (fun r : ℚ => (r:ℝ)) ∩ {0}ᶜ
  have h : Dense (Set.univ.pi cells) := by
    apply dense_pi
    intro i _
    unfold cells
    split
    · exact dense_irrational
    · exact dense_nonzero_rat
  apply h.mono
  intro w hw
  have hh := Set.mem_univ_pi.mp hw
  have ha : Irrational (w a) := by simpa [cells] using hh a
  have hb : w b ∈ Set.range (fun r : ℚ => (r:ℝ)) ∩ ({0}ᶜ : Set ℝ) := by
    simpa [cells,hba] using hh b
  obtain ⟨q,hq⟩ := hb.1
  change (q:ℝ) = w b at hq
  have hbn : w b ≠ 0 := hb.2
  refine ⟨fun he => ha.ne_zero (congrFun he a),?_⟩
  rintro v _ ⟨t,_,ht⟩
  have hn : (v b:ℝ) ≠ 0 := by
    intro hzero
    exact hbn ((ht b).trans (by rw [hzero,mul_zero]))
  apply ha.ne_rat (q * (v a:ℚ) / (v b:ℚ))
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_intCast,Rat.cast_intCast,hq,
    ht a,ht b,eq_div_iff hn]
  ring

/-- The complement of a nonzero integral line is open. A nonzero coordinate
of the direction determines the only possible scalar. -/
private theorem open_off_line {v : Vec d} (hv : v ≠ 0) :
    IsOpen {w : Fin d → ℝ | ¬ OnLine w v} := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : (v j:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  have he : {w : Fin d → ℝ | ¬ OnLine w v} =
      ⋃ i, {w : Fin d → ℝ | w i ≠ w j / (v j:ℝ) * (v i:ℝ)} := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro hn
      by_contra! h
      exact hn ⟨_,h⟩
    · rintro ⟨i,hi⟩ ⟨t,ht⟩
      apply hi
      rw [ht i,ht j,mul_div_cancel_right₀ _ hj']
  rw [he]
  apply isOpen_iUnion
  intro i
  exact isOpen_ne_fun (continuous_apply i)
    (((continuous_apply (A:=fun _ : Fin d => ℝ) j).div_const (v j:ℝ)).mul_const (v i:ℝ))

/-- In all dimensions the irrational directions form a countable intersection
of open sets. -/
theorem irrational_gdelta (d : ℕ) :
    IsGδ {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by
  have he : {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} =
      ({0}ᶜ : Set (Fin d → ℝ)) ∩
        ⋂ v : {v : Vec d // v ≠ 0}, {w : Fin d → ℝ | ¬ OnLine w v.val} := by
    ext w
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hw,h⟩
      refine ⟨hw,fun v => ?_⟩
      exact (primitive_rays w hw (weight v.val)).mpr (fun u hu _ => h u hu)
        v.val v.property le_rfl
    · rintro ⟨hw,h⟩
      refine ⟨hw,fun v hv => ?_⟩
      exact (primitive_rays w hw (weight v)).mp (fun u hu _ => h ⟨u,hu⟩) v hv le_rfl
  rw [he]
  exact isOpen_compl_singleton.isGδ.inter
    (IsGδ.iInter (fun v => (open_off_line v.property).isGδ))

theorem irrational_interior_empty (hd : 0 < d) :
    interior {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} = ∅ := by
  apply Set.eq_empty_of_subset_empty
  rw [← (rational_dense hd).interior_compl]
  apply interior_mono
  rintro w ⟨_,h⟩ ⟨v,hv,hr⟩
  exact h v hv hr

theorem irrational_not_open (hd : 2 ≤ d) :
    ¬ IsOpen {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by
  intro ho
  exact (irrational_dense hd).nonempty.ne_empty
    (ho.interior_eq.symm.trans (irrational_interior_empty (by omega)))

open Resolution

/-- The real character and the integral character associated to a lattice quotient. -/
def realAt {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (w : Fin d → ℝ) (g : J) :=
  evalR w (p g).toAdd

def intAt {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (v : Vec d) :
    J →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (pair v (p g).toAdd)
  map_one' := by rw [map_one]; exact congrArg Multiplicative.ofAdd (pair_zero v)
  map_mul' g h := by rw [map_mul,toAdd_mul]; simp [pair,mul_add,sum_add_distrib]

/-- All conclusions here are independent of the geometric inputs. -/
def VerifiedPart {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) : Prop :=
  Group.FG J ∧ (∀ g : J, ∀ k : ℕ, 0 < k → g^k = 1 → g = 1) ∧
  (∃ e : Multiplicative (Vec d) →* J, ∀ z, p (e z) = z) ∧
  (∃ e : MulAut J, Involutive e ∧ ∀ g, p (e g) = (p g)⁻¹) ∧
  (∀ χ : J → ℝ, (∀ g h, χ (g*h) = χ g + χ h) → ∃! f : Vec d →+ ℝ, ∀ g, χ g = f (p g).toAdd) ∧
  (∀ χ : J → ℝ, RealCharacter J χ ↔ ∃! w : Fin d → ℝ, w ≠ 0 ∧ χ = realAt p w) ∧
  (∃ e : {w : Fin d → ℝ // w ≠ 0} ≃ₜ {χ : J → ℝ // RealCharacter J χ},
    ∀ w, (e w).val = realAt p w.val) ∧
  Nonempty (Quotient (positiveRays (RealCharacter J)) ≃ₜ Metric.sphere (0 : Fin d → ℝ) 1) ∧
  (∀ v : Vec d, Primitive v → Surjective (intAt p v) ∧ (Group.FG (intAt p v).ker ↔ 1 < weight v)) ∧
  ∀ (R : Type) [CommRing R] [Nontrivial R],
    (∀ D₀ : AddSubgroup (Vec d), ∀ m, TypeFP (D₀.toSubgroup.comap p) R m → Avoids D₀ m) ∧
    (∀ v : Vec d, Primitive v → ¬ TypeFP (intAt p v).ker R (weight v)) ∧
    (∀ w : Fin d → ℝ, w ≠ 0 → (HomSigma J R (realAt p w) 1 ↔
      ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v)) ∧
    ∀ w : Fin d → ℝ, ∀ m, HomSigma J R (realAt p w) m →
      ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v

theorem properties (hd : 0 < d) : VerifiedPart (project d) :=
  ⟨G_fg hd,G_torsion_free,⟨embed d,split_project⟩,antipodal d,full_character,
    character_sphere,⟨characterHomeomorph d,fun _ => rfl⟩,⟨characterSphereHomeomorph d⟩,
    fun v hv => ⟨integral_onto v hv,integral_fg hd v hv⟩,
    fun R _ _ => ⟨fun D₀ m hf => Classical.byContradiction (fun hn => overG_not_fp D₀ m hn R hf),
      integral_not_fp R,sigma_one hd R,pull_necessary R⟩⟩

theorem verified_extension (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p :=
  ⟨G d,inferInstance,project d,properties hd⟩

/-- The two comparisons between geometric and module-theoretic finiteness. -/
def ComparisonInput : Prop :=
  ∀ (J : Type) [Group J] (m : ℕ) (R : Type) [CommRing R] [Nontrivial R],
    (TypeF J m → TypeFP J R m) ∧ (AllF J → ∀ χ, InSigma J χ m → HomSigma J R χ m)

/-- The stated formulas for all coefficient rings and all degrees. -/
def AllDegrees {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) : Prop :=
  AllF J ∧ (∀ v : Vec d, Primitive v → ∀ m, TypeF (intAt p v).ker m ↔ m < weight v) ∧
  ∀ (R : Type) [CommRing R] [Nontrivial R] (m : ℕ),
    (∀ D₀ : AddSubgroup (Vec d), (TypeF (D₀.toSubgroup.comap p) m ↔ Avoids D₀ m) ∧
      (TypeFP (D₀.toSubgroup.comap p) R m ↔ Avoids D₀ m)) ∧
    ∀ w : Fin d → ℝ, w ≠ 0 → (InSigma J (realAt p w) m ↔ HomSigma J R (realAt p w) m) ∧
      (HomSigma J R (realAt p w) m ↔ ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v)

theorem all_degrees_formula (hd : 0 < d) (hb : BrownInput) (ht : AllF T)
    (km : GraphWreathInput) (ca : CentralActionInput) (fi : FIndexInput)
    (si : SigmaIndexInput) (cp : ComparisonInput) : AllDegrees (project d) := by
  have hm := fun s => mark_all s circle_oligo (circleKeep_all hb ht km) km
  have hf : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix (circleGraph d) ⊤ a) :=
    fun _ a => circle_stabilizers km hm a
  have hall := G_all hd km fi hf
  refine ⟨hall,?_,fun R _ _ m => ⟨?_,?_⟩⟩
  · intro v hv m
    refine ⟨fun h => ?_,integral_typeF hd km fi v hv
      (fun _ a => circle_stabilizers_over km hm _ a) m⟩
    exact lt_of_not_ge fun he => integral_not_fp ℤ v hv
      (typeFP_of_le he ((cp (integral v).ker m ℤ).1 h))
  · intro D₀
    have hp := circle_typeF hd km fi D₀ (fun _ a => circle_stabilizers_over km hm _ a) m
    have hfp := (cp (overG D₀) m R).1
    have hn : TypeFP (overG D₀) R m → Avoids D₀ m :=
      fun h => Classical.byContradiction fun ha => overG_not_fp D₀ m ha R h
    exact ⟨⟨hn ∘ hfp,hp⟩,⟨hn,hfp ∘ hp⟩⟩
  · intro w hw
    have hp := sigma_positive hd km ca si hf hall w hw m
    have hfp := (cp (G d) m R).2 hall (pull w)
    have hn := pull_necessary R w m
    exact ⟨⟨hfp,hp ∘ hn⟩,⟨hn,hfp ∘ hp⟩⟩

theorem extension_formula (hd : 0 < d) (hb : BrownInput) (ht : AllF T)
    (km : GraphWreathInput) (ca : CentralActionInput) (fi : FIndexInput)
    (si : SigmaIndexInput) (cp : ComparisonInput) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧ AllDegrees p :=
  ⟨G d,inferInstance,project d,properties hd,all_degrees_formula hd hb ht km ca fi si cp⟩

theorem same_group (form : AllDegrees (project 2)) : ThreeProperties (G 2) := by
  let : Infinite Points := infinite_points
  have chart (x : ℝ) (m : ℕ) :
      InSigma (G 2) (pull (fun i : Fin 2 => if i = 0 then x else 1)) m ↔ x ∈ Chart action m := by
    obtain ⟨h,h'⟩ := (form.2.2 ℤ m).2 _ (slope_nonzero x)
    exact (h.trans h').trans (stabilizer_rays action (by decide : 0 < 2) _ (slope_nonzero x) m).symm
  refine ⟨form.1,fun m => ?_,?_,?_⟩
  · by_contra h
    apply (chart_strict action m).2
    intro x hx
    apply (chart x (m+1)).mp
    by_contra h'
    exact h ⟨_,(chart x m).mpr hx,h'⟩
  · rintro ⟨s,hs,hspec⟩
    let line (x : ℝ) := pull (fun i : Fin 2 => if i = 0 then x else 1)
    have hline : Continuous line := (continuous_pull 2).comp (show Continuous
        (fun x : ℝ => fun i : Fin 2 => if i = 0 then x else (1:ℝ)) by
      apply continuous_pi
      intro i
      by_cases hi : i = 0
      · simp only [hi,ite_true]
        exact continuous_id
      · simp [hi,continuous_const])
    have he : (⋂ m : ℕ, Chart action m) = line ⁻¹' s := by
      ext x
      rw [Set.mem_iInter,Set.mem_preimage,hspec _ (pull_real _ (slope_nonzero x))]
      exact (forall_congr' (chart x)).symm
    apply (chart_limit action).2.2.2
    rw [he]
    exact hs.preimage hline
  · obtain ⟨K,hi,hk⟩ := covers
    refine ⟨K,hi,fun n => ?_⟩
    obtain ⟨hK,hne,f,hf,⟨e⟩,_⟩ := hk n
    have hv : Primitive (slope n) := ⟨step (1,false),by simp [pair,step,slope]⟩
    have hw : weight (slope n) = n+1 := by simp [weight,Fin.sum_univ_two,slope]
    refine ⟨hK,hne,f,hf,typeF_equiv e.symm ((form.2.1 _ hv _).mpr (by omega)),fun h => ?_⟩
    have := (form.2.1 _ hv _).mp (typeF_equiv e h)
    omega

theorem full_reduction (hb : BrownInput) (ht : AllF T) (km : GraphWreathInput)
    (ca : CentralActionInput) (fi : FIndexInput) (si : SigmaIndexInput) (cp : ComparisonInput) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)),
      VerifiedPart p ∧ AllDegrees p ∧ ThreeProperties J := by
  have h := all_degrees_formula (by decide : 0 < 2) hb ht km ca fi si cp
  exact ⟨G 2,inferInstance,project 2,properties (by decide),h,same_group h⟩

open Resolution in
/-- The first two homological Sigma inclusions are strict on the full
character space of the same rank-two group, over every nonzero ring. -/
theorem first_drops (R : Type) [CommRing R] [Nontrivial R] (m : ℕ) (hm : m ≤ 1) :
    {χ | HomSigma (G 2) R χ (m+1)} ⊂ {χ | HomSigma (G 2) R χ m} := by
  refine ⟨?_,?_⟩
  · rintro χ ⟨hc,hf⟩
    exact ⟨hc,typeFP_of_le (Nat.le_succ m) hf⟩
  intro h
  let w := fun i : Fin 2 => if i = 0 then (m:ℝ) else 1
  have hw : w ≠ 0 := by
    intro hz
    have := congrFun hz 1
    simp [w] at this
  have hs : HomSigma (G 2) R (pull w) m := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl|rfl
    · exact ⟨pull_real _ hw,fp_zero _ _⟩
    · apply (sigma_one (by decide) R w hw).mpr
      apply (dyadic_sigma_one (by decide) R w hw).mp
      simpa [w,sigmaPath] using (sharp_second_degree R).2.2.2.1
  have hv : Primitive (slope m) := ⟨step (1,false),by simp [pair,step,slope]⟩
  have hv' : weight (slope m) = m+1 := by simp [weight,Fin.sum_univ_two,slope]
  apply pull_necessary R w (m+1) (h hs) (slope m) hv hv'.le
  exact ⟨1,one_pos,fun i => by simp [w,slope]⟩

open Resolution

/-- The abelian rank is witnessed by the dimension of the real character space. -/
theorem betti_realization (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)) (A : Submodule ℝ (J → ℝ)),
      VerifiedPart p ∧ (∀ χ, χ ∈ A ↔ ∀ g h, χ (g*h) = χ g + χ h) ∧ Module.finrank ℝ A = d :=
  ⟨G d,inferInstance,project d,realCharacterSpace d,properties hd,fun _ => Iff.rfl,
    realCharacterSpace_finrank d⟩

/-- All rational rays are absent from the intersection. Hence even without
the positive inclusion the intersection has empty interior in coordinates. -/
theorem intersection_thin (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        interior {w : Fin d → ℝ | ∀ m, HomSigma J R (realAt p w) m} = ∅ := by
  refine ⟨G d,inferInstance,project d,properties hd,fun R _ _ => ?_⟩
  apply Set.eq_empty_of_subset_empty
  rw [← irrational_interior_empty hd]
  apply interior_mono
  intro w hw
  refine ⟨(pull_iff w).mp (hw 0).choose,fun v hv => ?_⟩
  exact pull_necessary R w _ (hw (weight v)) v hv le_rfl

theorem verified_rank_two :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)), VerifiedPart p ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] (m : ℕ), m ≤ 1 →
        {χ | HomSigma J R χ (m+1)} ⊂ {χ | HomSigma J R χ m}) ∧
      ∃ K : ℕ → Subgroup J, Injective K ∧
        ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
          Surjective f ∧ Nonempty (f.ker ≃* (intAt p (slope n)).ker) ∧
          (Group.FG f.ker ↔ 0 < n) ∧ ∀ (R : Type) [CommRing R] [Nontrivial R],
            ¬ TypeFP f.ker R (n+1) :=
  ⟨G 2,inferInstance,project 2,properties (by decide),first_drops,covers⟩

abbrev RaySpace (J : Type) [Group J] := Quotient (positiveRays (RealCharacter J))
def missed (J : Type) [Group J] : Set (RaySpace J) :=
  {r | ∃ χ : {x : J → ℝ // RealCharacter J x},
    Quotient.mk (positiveRays (RealCharacter J)) χ = r ∧ ¬ ∀ m, InSigma J χ.val m}

/-- The exceptional set in the quotient is a countable union of singletons
or empty sets, one for each integral covector. -/
theorem countable_missed {J : Type} [Group J] (p : J →* Multiplicative (Vec d))
    (hv : VerifiedPart p) (hf : AllDegrees p) : (missed J).Countable := by
  let bad (v : Vec d) : Set (RaySpace J) :=
    {r | ∃ χ : {x : J → ℝ // RealCharacter J x},
      Quotient.mk (positiveRays (RealCharacter J)) χ = r ∧
        ∃ t : ℝ, 0 < t ∧ ∀ g, χ.val g = t * (pair v (p g).toAdd : ℝ)}
  have hsmall (v : Vec d) : (bad v).Subsingleton := by
    rintro x ⟨χ,rfl,t,ht,he⟩ y ⟨ψ,rfl,u,hu,hu'⟩
    apply Quotient.sound
    refine ⟨t/u,div_pos ht hu,fun g => ?_⟩
    rw [he,hu',← mul_assoc,div_mul_cancel₀ _ hu.ne']
  refine (Set.countable_iUnion fun v => (hsmall v).countable).mono ?_
  rintro r ⟨χ,rfl,hχ⟩
  obtain ⟨m,hm⟩ := not_forall.mp hχ
  obtain ⟨w,⟨hw,he⟩,_⟩ := (hv.2.2.2.2.2.1 χ.val).mp χ.property
  rw [he] at hm
  obtain ⟨h₁,h₂⟩ := (hf.2.2 ℤ m).2 w hw
  have hn := mt (h₁.trans h₂).mpr hm
  push Not at hn
  obtain ⟨v,_,_,t,ht,hwv⟩ := hn
  apply Set.mem_iUnion.mpr
  refine ⟨v,χ,rfl,t,ht,fun g => ?_⟩
  rw [he]
  simp only [realAt,evalR,pair,Int.cast_sum,Int.cast_mul,mul_sum,hwv,mul_assoc]

open MeasureTheory in
theorem limit_measure {J : Type} [Group J] (p : J →* Multiplicative (Vec d))
    (hv : VerifiedPart p) (hf : AllDegrees p) [MeasurableSpace (RaySpace J)]
    (μ : Measure (RaySpace J)) [NullSingletonClass μ] : μ (missed J) = 0 :=
  (countable_missed p hv hf).measure_zero μ

/-- On the quotient by positive scaling, both the excluded rays and
the rays surviving in every degree are dense. -/
theorem ray_density {J : Type} [Group J] (p : J →* Multiplicative (Vec d))
    (hd : 2 ≤ d) (hv : VerifiedPart p) (hf : AllDegrees p) :
    Dense (missed J) ∧ Dense (missed J)ᶜ := by
  obtain ⟨e,he⟩ := hv.2.2.2.2.2.2.1
  let π : {w : Fin d → ℝ // w ≠ 0} → RaySpace J :=
    fun w => Quotient.mk (positiveRays (RealCharacter J)) (e w)
  have hπ : Continuous π := continuous_quotient_mk'.comp e.continuous
  have hs : Surjective π := Quotient.mk_surjective.comp e.surjective
  have ho : IsOpenMap (fun w : {w : Fin d → ℝ // w ≠ 0} => w.val) :=
    (isOpen_compl_singleton (x := (0 : Fin d → ℝ))).isOpenMap_subtypeVal
  constructor
  · have hr := (rational_dense (show 0 < d by omega)).preimage ho
    apply (hs.denseRange.dense_image hπ hr).mono
    rintro _ ⟨w,⟨v,hv',hray⟩,rfl⟩
    refine ⟨e w,rfl,fun hall => ?_⟩
    have hm := hall (weight v)
    rw [he] at hm
    obtain ⟨h₁,h₂⟩ := (hf.2.2 ℤ (weight v)).2 w.val w.property
    exact (h₁.trans h₂).mp hm v hv' le_rfl hray
  · have hi := (irrational_dense hd).preimage ho
    apply (hs.denseRange.dense_image hπ hi).mono
    rintro _ ⟨w,⟨_,hirr⟩,rfl⟩ ⟨χ,hχ,hn⟩
    obtain ⟨t,ht,hscale⟩ := Quotient.exact hχ
    apply hn
    intro m
    rw [show χ.val = fun g => t * (e w).val g from funext hscale,
      sigma_scale _ ht,he]
    obtain ⟨h₁,h₂⟩ := (hf.2.2 ℤ m).2 w.val w.property
    exact (h₁.trans h₂).mpr (fun v hv' _ => hirr v hv')

open Resolution

theorem all_strict {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (hd : 2 ≤ d)
    (hv : VerifiedPart p) (hf : AllDegrees p) (R : Type) [CommRing R] [Nontrivial R] (m : ℕ) :
    {χ | InSigma J χ (m+1)} ⊂ {χ | InSigma J χ m} ∧
    {χ | HomSigma J R χ (m+1)} ⊂ {χ | HomSigma J R χ m} := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hi : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  let v : Vec d := fun k => if i = k then m else if j = k then 1 else 0
  let w : Fin d → ℝ := fun k => (v k:ℝ)
  have hw : w ≠ 0 := by intro h; have := congrFun h j; simp [w,v,hi] at this
  have hpr : Primitive v := ⟨step (j,false),by simp [pair,step,v,hi,mul_ite]⟩
  have hwt : weight v = m+1 := by
    have h (k : Fin d) : (v k).natAbs =
        (if i = k then m else 0) + (if j = k then 1 else 0) := by
      by_cases h : i = k
      · subst k
        simp [v,hi.symm]
      · simp [v,h,apply_ite Int.natAbs]
    simp [weight,h,sum_add_distrib]
  have hn : ¬ HomSigma J R (realAt p w) (m+1) := by
    intro h
    exact ((hf.2.2 R _).2 _ hw).2.mp h v hpr hwt.le ⟨1,one_pos,fun _ => (one_mul _).symm⟩
  have hp : HomSigma J R (realAt p w) m := by
    apply ((hf.2.2 R _).2 _ hw).2.mpr
    rintro u hu hle ⟨t,ht,he⟩
    have hne : u ≠ 0 := by rintro rfl; obtain ⟨z,hz⟩ := hu; simp [pair] at hz
    have ho := full_order_oligo (X:=ℚ)
    have ha := (orbit_threshold ho (perp v) m).mp
      ((primitive_threshold ho hpr m).mpr (by omega))
    obtain ⟨z,hz,hnz⟩ := ha u hne hle
    change pair v z = 0 at hz
    have heq : (pair v z:ℝ) = t * (pair u z:ℝ) := by
      rw [show (pair v z:ℝ) = evalR w z by simp [pair,evalR,w]]
      simp only [evalR,pair,Int.cast_sum,Int.cast_mul,mul_sum,he,mul_assoc]
    rw [hz,Int.cast_zero] at heq
    exact hnz (Int.cast_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left ht.ne'))
  have compare (χ : J → ℝ) (hc : RealCharacter J χ) (n : ℕ) :
      InSigma J χ n ↔ HomSigma J R χ n := by
    obtain ⟨u,⟨hu,rfl⟩,_⟩ := (hv.2.2.2.2.2.1 χ).mp hc
    exact ((hf.2.2 R n).2 _ hu).1
  have hle : {χ | HomSigma J R χ (m+1)} ⊆ {χ | HomSigma J R χ m} := by
    rintro χ ⟨hc,h⟩
    exact ⟨hc,typeFP_of_le (Nat.le_succ _) h⟩
  refine ⟨⟨?_,?_⟩,hle,fun h => hn (h hp)⟩
  · intro χ h
    exact (compare χ h.1 _).mpr (hle ((compare χ h.1 _).mp h))
  · intro h
    exact hn ((compare _ hp.choose _).mp (h ((compare _ hp.choose _).mpr hp)))

end Circle
end
end
end Schesler
