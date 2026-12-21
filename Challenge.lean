/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
The final group finiteness conclusions are conditional on OrderInput
and GraphWreathInput. The orbit and real stabilizer results are unconditional
under their stated order and action hypotheses. Review the exact quantifiers
below. Deliberate statement holes occur only in this Challenge module.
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

theorem gauge_criterion (hx : Injective x) (hy : Injective y)
    (s : Finset I) (a : I → ℤ) :
    (∃ u : X →₀ ℤ, ∀ i ∈ s, u (x i) - u (y i) = a i) ↔
    ∀ t ⊆ s, ClosedEdges x y t → ∑ i ∈ t, a i = 0 := by sorry
end Incidence
/-- The character with coefficients (n,1). -/
def slope (n : ℕ) : Vec 2 := fun i => if i = 0 then n else 1

/-- Projection of the subgroup fixing the arrows pointwise, including
their labels. A translation belongs if some gauge corrects its effect. -/
def Liftable (p : Pattern X d n) (z : Vec d) : Prop :=
  ∃ u : X →₀ ℤ, ∀ i, u (p.x i) - u (p.y i) + pair (step (p.c i)) z = 0

theorem stabilizer_projection (p : Pattern X d n) (z : Vec d) :
    Liftable p z ↔ ∀ s : Finset (Fin n), ClosedEdges p.x p.y s →
      pair (signature p.c s) z = 0 := by sorry

theorem orbit_threshold [Infinite X] {P : Set (X ≃o X)} (hp : Oligo P)
    (D : AddSubgroup (Vec d)) (m : ℕ) :
    Through P D m ↔ Avoids D m := by sorry

theorem primitive_threshold [Infinite X] {P : Set (X ≃o X)} (hp : Oligo P)
    {v : Vec d} (hv : Primitive v) (m : ℕ) :
    Through P (perp v) m ↔ m < weight v := by sorry

theorem concrete_all_levels (n m : ℕ) :
    Through (Set.univ : Set (ℚ ≃o ℚ)) (perp (slope n)) m ↔ m ≤ n := by sorry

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

theorem visible_iff [Infinite X] (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    Visible X w m ↔ ∀ v : Vec d, v ≠ 0 → weight v ≤ m → ¬ OnLine w v := by sorry

theorem visible_forever [Infinite X] (w : Fin d → ℝ) (hw : w ≠ 0) :
    (∀ m, Visible X w m) ↔ ∀ v : Vec d, v ≠ 0 → ¬ OnLine w v := by sorry

theorem pair_zero (v : Vec d) : pair v 0 = 0 := by simp [pair]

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

theorem graph_threshold [Infinite X] (A : OrderAction U X) (hp : Oligo (Set.range A.go))
    (hd : 0 < d) (D : AddSubgroup (Vec d)) (m : ℕ) :
    OrbitTest (arrows A d) (over A D) m ↔ Avoids D m := by sorry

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

theorem epimorphism_and_orbits [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (n : ℕ) :
    Surjective (character A (slope n)) ∧
    ∀ m, OrbitTest (arrows A 2) (coord A (slope n)).ker m ↔ m ≤ n := by sorry

theorem rational_action :
    ∃ (U : Type) (_ : Group U) (A : OrderAction U ℚ), Oligo (Set.range A.go) ∧
      ∀ n : ℕ, Surjective (character A (slope n)) ∧
      ∀ m, OrbitTest (arrows A 2) (coord A (slope n)).ker m ↔ m ≤ n := by sorry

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
/-- Equality to the positive ray through an integral vector. -/
def OnRay (w : Fin d → ℝ) (v : Vec d) :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, w i = t * (v i : ℝ)

/-- Nonvanishing on the actual pointwise stabilizer of each ordered clique.
The acting group includes finitely supported endpoint gauges. -/
def Nonvanishing (A : OrderAction U X) (w : Fin d → ℝ) (m : ℕ) : Prop :=
  ∀ n ≤ m, ∀ a : Cliques (arrows A d) n, ∃ g ∈ pointFix (arrows A d) ⊤ a.val,
    evalR w (Z g) ≠ 0

theorem stabilizer_rays [Infinite X] (A : OrderAction U X)
    (hd : 0 < d) (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    Nonvanishing A w m ↔ ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by sorry

/-- On the affine chart of positive rays represented by (x,1), collect
the slopes passing the pointwise stabilizer test through degree m. -/
def Chart (A : OrderAction U X) (m : ℕ) : Set ℝ :=
  {x | Nonvanishing A (fun i : Fin 2 => if i = 0 then x else 1) m}

section Slopes
variable [Infinite X] (A : OrderAction U X)

theorem chart_formula (x : ℝ) (m : ℕ) :
    x ∈ Chart A m ↔ ∀ a b : ℤ, b ≠ 0 → a.natAbs + b.natAbs ≤ m → x ≠ a / b := by sorry

theorem chart_strict (m : ℕ) : Chart A (m+1) ⊂ Chart A m := by sorry

theorem chart_limit :
    (⋂ m : ℕ, Chart A m) = {x | Irrational x} ∧
    Dense (⋂ m : ℕ, Chart A m) ∧ interior (⋂ m : ℕ, Chart A m) = ∅ ∧
    ¬ IsOpen (⋂ m : ℕ, Chart A m) := by sorry
end Slopes

theorem finite_cover {G : Type} [Group G] (χ : G →* Multiplicative ℤ)
    (hχ : Surjective χ) (n : ℕ) :
    ∃ H : Subgroup G, H.index = n+2 ∧ H ≠ ⊤ ∧
      ∃ f : H →* Multiplicative ℤ, Surjective f ∧ Nonempty (f.ker ≃* χ.ker) := by sorry
/-- The proper, pairwise distinct finite-index formulation of Problem 21.119. -/
def ProperFamily : Prop :=
  ∃ (G : Type) (_ : Group G), AllF G ∧ ∃ H : ℕ → Subgroup G, Injective H ∧
    ∀ n, (H n).index = n+2 ∧ H n ≠ ⊤ ∧ ∃ f : H n →* Multiplicative ℤ,
      Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1)

theorem proper_of_single (hs : SingleGroup) : ProperFamily := by sorry

/- The following statements use external mathematical assumptions. -/

theorem kernel_threshold [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hm : ∀ s, AllF (marked A s))
    (crit : ArtinCriterion)
    (hd : 0 < d) {v : Vec d} (hv : Primitive v) (m : ℕ) :
    TypeF (character A v).ker m ↔ m < weight v := by sorry

theorem ambient_all [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hm : ∀ s, AllF (marked A s))
    (crit : ArtinCriterion) (hd : 0 < d) :
    AllF (Ambient A d) := by sorry

theorem reduction (seed : OrderedSeed)
    (crit : ArtinCriterion) : SingleGroup := by sorry

theorem proper_reduction (seed : OrderedSeed) (crit : ArtinCriterion) : ProperFamily := by sorry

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

theorem marked_all (hp : Oligo (Set.range A.go)) (hf : ∀ t, AllF (keep A t))
    (crit : ArtinCriterion) : AllF (marked A s) := by sorry
end Lamps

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

theorem restricted_criterion (km : GraphWreathInput)
    (hf : ∀ n, ∀ a : Fin n → V, AllF (pointFix L K a)) (m : ℕ) :
    TypeF (preimageGroup L K) m ↔ OrbitTest L K m := by sorry
end Restrict

theorem artin_criterion (km : GraphWreathInput) : ArtinCriterion := by sorry

theorem lattice_threshold [Infinite X] (A : OrderAction U X) (hd : 0 < d)
    (hp : Oligo (Set.range A.go)) (hf : ∀ s, AllF (keep A s))
    (km : GraphWreathInput) (D : AddSubgroup (Vec d)) (m : ℕ) :
    TypeF (preimageGroup (arrows A d) (over A D)) m ↔ Avoids D m := by sorry

theorem schesler_reduction (input : OrderInput) (km : GraphWreathInput) :
    SingleGroup ∧ ProperFamily := by sorry

end
end Schesler
