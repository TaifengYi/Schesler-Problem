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

end
end Schesler
