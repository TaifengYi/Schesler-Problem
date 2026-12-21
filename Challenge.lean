/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
The geometric conclusions have explicit hypotheses, including
BrownInput, GraphWreathInput, DiscreteInput and CentralActionInput.
Only this Challenge module has deliberate statement holes.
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

@[expose] public section

open Finset Function

namespace Schesler

noncomputable section
abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Color (d : ℕ) := Fin d × Bool
variable {d n m : ℕ}
def step (a : Color d) : Vec d :=
  fun j => if a.1 = j then (if a.2 then -1 else 1) else 0
def weight (v : Vec d) := ∑ j, (v j).natAbs
def pair (v z : Vec d) := ∑ j, v j * z j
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
def Primitive (v : Vec d) := ∃ z, pair v z = 1
def Avoids (D : AddSubgroup (Vec d)) (m : ℕ) : Prop :=
  ∀ v : Vec d, v ≠ 0 → weight v ≤ m → ∃ z ∈ D, pair v z ≠ 0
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
def Oligo (P : Set (X ≃o X)) : Prop :=
  ∀ n : ℕ, Few (fun a b : (Fin n → X) × (Fin n → X) =>
    ∃ g ∈ P, (∀ i, g (a.1 i) = b.1 i) ∧ (∀ i, g (a.2 i) = b.2 i))
def Through (P : Set (X ≃o X)) (D : AddSubgroup (Vec d)) (m : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ m → Few (Move (n := n) P D)
def ClosedEdges {I : Type} (x y : I → X) (s : Finset I) := s.image x = s.image y
def signature {I : Type} (c : I → Color d) (s : Finset I) : Vec d := ∑ i ∈ s, step (c i)
section Incidence
variable {I : Type} {x y : I → X}
theorem gauge_criterion (hx : Injective x) (hy : Injective y)
    (s : Finset I) (a : I → ℤ) :
    (∃ u : X →₀ ℤ, ∀ i ∈ s, u (x i) - u (y i) = a i) ↔
    ∀ t ⊆ s, ClosedEdges x y t → ∑ i ∈ t, a i = 0 := by sorry
end Incidence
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
def evalR (w : Fin d → ℝ) (z : Vec d) := ∑ j, w j * (z j : ℝ)
/-- The character is nonzero on the lattice projections of the pointwise
stabilizers of every clique of size at most m, including the empty clique. -/
def Visible (X : Type) [LinearOrder X] (w : Fin d → ℝ) (m : ℕ) :=
  (∃ z, evalR w z ≠ 0) ∧ ∀ n ≤ m, ∀ p : Pattern X d n,
    ∃ z, Liftable p z ∧ evalR w z ≠ 0
def OnLine (w : Fin d → ℝ) (v : Vec d) :=
  ∃ t : ℝ, ∀ i, w i = t * (v i : ℝ)
theorem visible_iff [Infinite X] (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    Visible X w m ↔ ∀ v : Vec d, v ≠ 0 → weight v ≤ m → ¬ OnLine w v := by sorry
theorem visible_forever [Infinite X] (w : Fin d → ℝ) (hw : w ≠ 0) :
    (∀ m, Visible X w m) ↔ ∀ v : Vec d, v ≠ 0 → ¬ OnLine w v := by sorry
theorem pair_zero (v : Vec d) : pair v 0 = 0 := by simp [pair]
structure OrderAction (U X : Type) [Group U] [LinearOrder X] where
  go : U → (X ≃o X)
  unit : ∀ x, go 1 x = x
  comp : ∀ g h x, go (g*h) x = go g (go h x)
variable {U : Type} [Group U]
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
abbrev Wreath (A : OrderAction U X) := Multiplicative (X →₀ ℤ) ⋊[gauges A] U
abbrev Actors (A : OrderAction U X) (d : ℕ) := Wreath A × Multiplicative (Vec d)
def B {A : OrderAction U X} (g : Actors A d) : X →₀ ℤ := g.1.left.toAdd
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
def Adj (a b : Arrow X d) : Prop :=
  a.j = b.j ∧ a.x ≠ b.x ∧ a.y ≠ b.y ∧ (a.x < a.y ∨ b.x < b.y)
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
structure GraphAction (H V : Type) [Group H] where
  edge : V → V → Prop
  sym : ∀ a b, edge a b → edge b a
  irr : ∀ a, ¬edge a a
  act : H → V → V
  one : ∀ a, act 1 a = a
  mul : ∀ g h a, act (g*h) a = act g (act h a)
  preserve : ∀ g a b, edge a b → edge (act g a) (act g b)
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
def Cliques (L : GraphAction H V) (n : ℕ) :=
  {a : Fin n → V // ∀ i k, i ≠ k → L.edge (a i) (a k)}
def Related (L : GraphAction H V) (K : Subgroup H) (a b : Cliques L n) :=
  ∃ g ∈ K, ∀ i, L.act g (a.val i) = b.val i
def OrbitTest (L : GraphAction H V) (K : Subgroup H) (m : ℕ) :=
  ∀ n : ℕ, n ≤ m → Few (Related (n:=n) L K)
def over (A : OrderAction U X) (D : AddSubgroup (Vec d)) : Subgroup (Actors A d) where
  carrier := {g | Z g ∈ D}
  one_mem' := D.zero_mem
  mul_mem' {g h} hg hh := D.add_mem (show Z g ∈ D from hg) (show Z h ∈ D from hh)
  inv_mem' {g} hg := D.neg_mem (show Z g ∈ D from hg)
theorem graph_threshold [Infinite X] (A : OrderAction U X) (hp : Oligo (Set.range A.go))
    (hd : 0 < d) (D : AddSubgroup (Vec d)) (m : ℕ) :
    OrbitTest (arrows A d) (over A D) m ↔ Avoids D m := by sorry
def relations (L : GraphAction H V) : Set (FreeGroup V) :=
  {r | ∃ a b, L.edge a b ∧ r =
    FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹}
abbrev RAAG (L : GraphAction H V) := PresentedGroup (relations L)
def letter (L : GraphAction H V) (a : V) : RAAG L := PresentedGroup.of a
theorem commute_letter (L : GraphAction H V) {a b : V} (he : L.edge a b) :
    letter L a * letter L b * (letter L a)⁻¹ * (letter L b)⁻¹ = 1 := by
  have e := PresentedGroup.one_of_mem (rels:=relations L)
    (x:=FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹)
    ⟨a,b,he,rfl⟩
  simp only [map_mul,map_inv] at e
  exact e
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
def artinAction (L : GraphAction H V) : H →* MulAut (RAAG L) where
  toFun g := MonoidHom.toMulEquiv (permute L g) (permute L g⁻¹)
    (by rw [perm_mul,inv_mul_cancel,perm_one]) (by rw [perm_mul,mul_inv_cancel,perm_one])
  map_one' := MulEquiv.ext fun x => DFunLike.congr_fun (perm_one L) x
  map_mul' g h := MulEquiv.ext fun x => (DFunLike.congr_fun (perm_mul L g h) x).symm
abbrev ProductGroup (L : GraphAction H V) := RAAG L ⋊[artinAction L] H
abbrev Ambient (A : OrderAction U X) (d : ℕ) := ProductGroup (arrows A d)
def coord (A : OrderAction U X) (v : Vec d) : Actors A d →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (pair v (Z g))
  map_one' := congrArg Multiplicative.ofAdd (pair_zero v)
  map_mul' g h := by
    change Multiplicative.ofAdd (pair v (Z g + Z h)) =
      Multiplicative.ofAdd (pair v (Z g) + pair v (Z h))
    simp [pair,mul_add,sum_add_distrib]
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
def AllF (G : Type) [Group G] := ∀ m, TypeF G m
def pointFix (L : GraphAction H V) (K : Subgroup H) (a : Fin n → V) : Subgroup H where
  carrier := {g | g ∈ K ∧ ∀ i, L.act g (a i) = a i}
  one_mem' := ⟨K.one_mem,fun _ => L.one _⟩
  mul_mem' {g h} hg hh := ⟨K.mul_mem hg.1 hh.1,fun i => by rw [L.mul,hh.2 i,hg.2 i]⟩
  inv_mem' {g} hg := ⟨K.inv_mem hg.1,fun i => by
    calc
      _ = L.act g⁻¹ (L.act g (a i)) := congrArg (L.act g⁻¹) (hg.2 i).symm
      _ = _ := by rw [← L.mul,inv_mul_cancel,L.one]⟩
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

namespace DyadicAction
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
theorem segment {a b c d : D} (hab : a < b) (hcd : c < d) :
    ∃ g : D ≃o D, PL g ∧ g a = c ∧ g b = d := by sorry
theorem interpolate {I : Type} [Fintype I] (x y : I → Points)
    (h : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    ∃ g : F, ∀ i, action.go g (x i) = y i := by sorry
theorem oligo : Oligo (Set.range action.go) := by sorry
theorem infinite_points : Infinite Points := by sorry
theorem stabilizer_exists (s : Finset Points) :
    Nonempty (keep action s ≃* (Fin (s.card+1) → F)) := by sorry
def BrownInput : Prop := ∀ r : ℕ, AllF (Fin (r+1) → F)
theorem pointwise_all (hb : BrownInput) (s : Finset Points) : AllF (keep action s) := by sorry
theorem order_input (brown : BrownInput) : OrderInput := by sorry
theorem concrete_orbits (n : ℕ) :
    Surjective (character action (slope n)) ∧
    ∀ m, OrbitTest (arrows action 2) (coord action (slope n)).ker m ↔ m ≤ n := by sorry
theorem concrete_reduction (brown : BrownInput) (km : GraphWreathInput) :
    SingleGroup ∧ ProperFamily := by sorry
end DyadicAction
section Geometric
variable {G Y : Type}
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
def InSigma (G : Type) [Group G] (χ : G → ℝ) (m : ℕ) : Prop :=
  RealCharacter G χ ∧ (m = 0 ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (cw : Topology.CWComplex (Set.univ : Set Y)) (r : G → Y → Y) (h : Y → ℝ),
      Nonempty Y ∧ (∀ i > m, IsEmpty (cw.cell i)) ∧
      Fills m (Set.univ : Set Y) Set.univ ∧ FiniteCellAction G cw r ∧
      Continuous h ∧ (∀ g y, h (r g y) = χ g + h y) ∧
      ∀ t : ℝ, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y})
def LimitOpen (G : Type) [Group G] : Prop :=
  ∃ s : Set (G → ℝ), IsOpen s ∧ ∀ χ, RealCharacter G χ → (χ ∈ s ↔ ∀ m, InSigma G χ m)
def ThreeProperties (G : Type) [Group G] : Prop :=
  AllF G ∧ (∀ m, ∃ χ, InSigma G χ m ∧ ¬ InSigma G χ (m+1)) ∧ ¬ LimitOpen G ∧
    ∃ H : ℕ → Subgroup G, Injective H ∧
    ∀ n, (H n).index = n+2 ∧ H n ≠ ⊤ ∧ ∃ f : H n →* Multiplicative ℤ,
      Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1)

end Geometric
def DiscreteInput : Prop :=
  ∀ (G : Type) [Group G] (χ : G →* Multiplicative ℤ), AllF G → Surjective χ →
    ∀ m, InSigma G (fun g => ((χ g).toAdd : ℝ)) m →
      InSigma G (fun g => -((χ g).toAdd : ℝ)) m → TypeF χ.ker m
def CentralActionInput : Prop :=
  ∀ (H V : Type) [Group H] (L : GraphAction H V) (χ : H → ℝ) (m : ℕ),
    AllF (ProductGroup L) → RealCharacter H χ → OrbitTest L ⊤ m →
    (∀ n, ∀ a : Fin n → V, AllF (pointFix L ⊤ a)) →
    (∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t) →
    InSigma (ProductGroup L) (fun g => χ g.right) m
def realLift (A : OrderAction U X) (w : Fin d → ℝ) (g : Ambient A d) : ℝ :=
  evalR w (Z g.right)
section SigmaInvariance
variable {G K : Type} [Group G] [Group K]
theorem sigma_precomp (e : K ≃* G) (χ : G → ℝ) (m : ℕ) :
    InSigma K (fun g => χ (e g)) m ↔ InSigma G χ m := by sorry
theorem sigma_scale (χ : G → ℝ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    InSigma G (fun g => t * χ g) m ↔ InSigma G χ m := by sorry
end SigmaInvariance
theorem central_witnesses (A : OrderAction U X) (w : Fin d → ℝ)
    (hnv : Nonvanishing A w m) (n : ℕ) (hn : n ≤ m) (a : Cliques (arrows A d) n) :
    ∃ b : pointFix (arrows A d) ⊤ a.val, (∀ t, Commute b t) ∧ evalR w (Z b.val) ≠ 0 := by sorry
theorem real_lift_character (A : OrderAction U X) (w : Fin d → ℝ) (hw : w ≠ 0) :
    RealCharacter (Ambient A d) (realLift A w) := by sorry
theorem proper_in_ambient [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hf : ∀ s, AllF (keep A s)) (km : GraphWreathInput) :
    ∃ K : ℕ → Subgroup (Ambient A 2), Injective K ∧
      ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
        Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1) := by sorry
/-- The slopes (x,1) form a continuous family for the topology of
pointwise convergence on real functions on the ambient group. -/
def sigmaPath (A : OrderAction U X) (x : ℝ) : Ambient A 2 → ℝ :=
  realLift A (fun i : Fin 2 => if i = 0 then x else 1)
theorem continuous_sigmaPath (A : OrderAction U X) : Continuous (sigmaPath A) := by sorry
section SigmaFormula
variable [Infinite X] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hf : ∀ s, AllF (keep A s))
    (km : GraphWreathInput) (dc : DiscreteInput) (ca : CentralActionInput)

include hp hf km dc ca
theorem sigma_nonvanishing (hd : 0 < d) (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    InSigma (Ambient A d) (realLift A w) m ↔ Nonvanishing A w m := by sorry
theorem sigma_formula (hd : 0 < d) (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    InSigma (Ambient A d) (realLift A w) m ↔
      ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by sorry
theorem sigma_chart (x : ℝ) (m : ℕ) :
    InSigma (Ambient A 2) (sigmaPath A x) m ↔ x ∈ Chart A m := by sorry
theorem sigma_chart_limit :
    {x : ℝ | ∀ m, InSigma (Ambient A 2) (sigmaPath A x) m} = {x | Irrational x} := by sorry
theorem three_properties : ThreeProperties (Ambient A 2) := by sorry
end SigmaFormula
theorem schesler_three (brown : DyadicAction.BrownInput) (km : GraphWreathInput)
    (disc : DiscreteInput) (suff : CentralActionInput) :
    ThreeProperties (Ambient DyadicAction.action 2) := by sorry
namespace Bar
variable {G R : Type} [Group G] [CommRing R]
def del (b : List G → R) : List G → R
  | [] => 0
  | x :: xs => b xs - del (fun ys => b (x :: ys)) xs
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
section Graph
variable (L : GraphAction H V) (K : Subgroup H)
theorem orbit_classes (R : Type) [CommRing R] (n : ℕ) (hn : n ≠ 0)
    (r : V → V → Prop) (ha : ∀ x y, r x y → ¬ r y x)
    (hr : ∀ g ∈ K, ∀ x y, r x y → r (L.act g x) (L.act g y))
    (vs : ℕ → Cliques L n)
    (hs : ∀ i, ∀ a b, a < b → r ((vs i).val a) ((vs i).val b))
    (ne : ∀ i j, Related L K (vs i) (vs j) → i = j) :
    IndependentClasses (preimageGroup L K) R n := by sorry
end Graph
theorem lattice_classes [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (D : AddSubgroup (Vec d))
    (v : Vec d) (hv : v ≠ 0) (hD : ∀ z ∈ D, pair v z = 0) :
    IndependentClasses (preimageGroup (arrows A d) (over A D)) R (weight v) := by sorry
theorem kernel_classes [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v) :
    IndependentClasses (character A v).ker R (weight v) := by sorry
theorem all_degrees (n : ℕ) :
    Surjective (character DyadicAction.action (slope n)) ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        IndependentClasses (character DyadicAction.action (slope n)).ker R (n+1) := by sorry
end Bar

namespace Resolution
abbrev Free (G R : Type) [CommRing R] (k : ℕ) := (G × Fin k) →₀ R
variable {G R M : Type} [Monoid G] [CommRing R] [AddCommGroup M] [Module R M]
def act {k : ℕ} (g : G) : Free G R k →ₗ[R] Free G R k :=
  Finsupp.lmapDomain R R fun i => (g * i.1, i.2)
structure Cover (ρ : G → M →ₗ[R] M) where
  rank : ℕ
  proj : Free G R rank →ₗ[R] M
  onto : Surjective proj
  equiv : ∀ g x, proj (act g x) = ρ g (proj x)
variable {ρ : G → M →ₗ[R] M}
def kerAct (p : Cover ρ) (g : G) : p.proj.ker →ₗ[R] p.proj.ker :=
  (act g).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [p.equiv, hx, map_zero]
def finiteRes (G R : Type) [Monoid G] [CommRing R] :
    ℕ → (M : Type) → [AddCommGroup M] → [Module R M] → (G → M →ₗ[R] M) → Prop
  | 0, _, _, _, ρ => Nonempty (Cover ρ)
  | n+1, _, _, _, ρ => ∃ p : Cover ρ, finiteRes G R n p.proj.ker (kerAct p)
def TypeFP (G R : Type) [Monoid G] [CommRing R] (n : ℕ) : Prop :=
  finiteRes G R n R fun _ => LinearMap.id
def positive {J : Type} [Group J] (χ : J →* Multiplicative ℤ) : Submonoid J where
  carrier := {g | 0 ≤ (χ g).toAdd}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change 0 ≤ (χ (g*h)).toAdd
    rw [map_mul, toAdd_mul]
    exact add_nonneg hg hh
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

open Bar
theorem not_fp_of_classes {J : Type} [Group J] [Nontrivial R] (h : Bar.IndependentClasses J R n) :
    ¬ TypeFP J R n := by sorry
theorem kernel_not_fp [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v) :
    ¬ TypeFP (character A v).ker R (weight v) := by sorry
theorem all_degrees_not_fp (n : ℕ) :
    Surjective (character DyadicAction.action (slope n)) ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        ¬ TypeFP (character DyadicAction.action (slope n)).ker R (n+1) := by sorry
theorem graph_not_fp (L : GraphAction H V) (χ : H →* Multiplicative ℤ)
    (onto : Surjective χ) (R : Type) [CommRing R] [Nontrivial R] (hn : n ≠ 0)
    (r : V → V → Prop) (ha : ∀ x y, r x y → ¬ r y x)
    (hr : ∀ g : H, ∀ x y, r x y → r (L.act g x) (L.act g y))
    (a : Cliques L n) (hs : ∀ i j, i < j → r (a.val i) (a.val j))
    (hfix : ∀ g : H, (∀ i, L.act g (a.val i) = a.val i) → χ g = 1) :
    ¬ TypeFP (positive (χ.comp (SemidirectProduct.rightHom : ProductGroup L →* H))) R n := by sorry
theorem positive_not_fp [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v) :
    ¬ TypeFP (positive (character A v)) R (weight v) := by sorry
theorem typeFP_of_le {m n : ℕ} (h : m ≤ n) (hf : TypeFP G R n) : TypeFP G R m := by sorry
theorem positive_not_fp_of_le [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (v : Vec d) (hv : Primitive v)
    {m : ℕ} (hm : weight v ≤ m) :
    ¬ TypeFP (positive (character A v)) R m := by sorry
theorem hom_sigma_necessary [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (w : Fin d → ℝ) (m : ℕ)
    (hs : HomSigma (Ambient A d) R (realLift A w) m) :
    ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by sorry
theorem hom_sigma_stabilizers [Infinite X] (A : OrderAction U X)
    (R : Type) [CommRing R] [Nontrivial R] (hd : 0 < d)
    (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ)
    (hs : HomSigma (Ambient A d) R (realLift A w) m) : Nonvanishing A w m := by sorry
theorem dyadic_omission (m : ℕ) (R : Type) [CommRing R] [Nontrivial R] :
    ¬ HomSigma (Ambient DyadicAction.action 2) R (sigmaPath DyadicAction.action m) (m+1) := by sorry
theorem transport_classes {J L : Type} [Group J] [Group L] (e : J ≃* L)
    (h : IndependentClasses L R n) : IndependentClasses J R n := by sorry
theorem proper_obstructions :
    ∃ K : ℕ → Subgroup (Ambient DyadicAction.action 2), Injective K ∧
      ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
        Surjective f ∧ ∀ (R : Type) [CommRing R] [Nontrivial R],
          IndependentClasses f.ker R (n+1) ∧ ¬ TypeFP f.ker R (n+1) := by sorry
end Resolution

section
variable (L : GraphAction H V)
theorem raag_torsion_free (g : RAAG L) (m : ℕ) (hm : 0 < m) (h : g^m = 1) : g = 1 := by sorry
end
theorem dyadic_torsion_free (d : ℕ) (g : Ambient DyadicAction.action d) (m : ℕ)
    (hm : 0 < m) (h : g ^ m = 1) : g = 1 := by sorry

namespace DyadicAction
theorem two_generators : ∃ a b : F, Subgroup.closure ({a,b} : Set F) = ⊤ := by sorry
theorem fg : Group.FG F := by sorry
end DyadicAction
theorem ambient_fg [Group.FG U] (A : OrderAction U X) (hd : 0 < d)
    (hp : Oligo (Set.range A.go)) : Group.FG (Ambient A d) := by sorry
theorem kernel_fg [Group.FG U] (A : OrderAction U X) (hd : 0 < d)
    (hp : Oligo (Set.range A.go)) {v : Vec d} (hv : Primitive v) (hw : 1 < weight v) :
    Group.FG (character A v).ker := by sorry

namespace Resolution
theorem fp_one_of_cayley (J : Type) [Monoid J] (R : Type) [CommRing R]
    (S : Set J) (hs : S.Finite)
    (hc : ∀ P : J → Prop, P 1 → (∀ g s, s ∈ S → (P g ↔ P (g*s))) → ∀ g, P g) :
    TypeFP J R 1 := by sorry
theorem fp_one_of_fg (J : Type) [Group J] [Group.FG J] (R : Type) [CommRing R] :
    TypeFP J R 1 := by sorry
theorem cayley_of_fp_one (J : Type) [Monoid J] (R : Type) [CommRing R] [Nontrivial R]
    (h : TypeFP J R 1) : ∃ S : Set J, S.Finite ∧
      ∀ P : J → Prop, P 1 → (∀ g s, s ∈ S → (P g ↔ P (g*s))) → ∀ g, P g := by sorry
theorem fg_of_fp_one (J : Type) [Group J] (R : Type) [CommRing R] [Nontrivial R]
    (h : TypeFP J R 1) : Group.FG J := by sorry
theorem sigma_one_graph [Group.FG H] (L : GraphAction H V) (χ : H → ℝ)
    (hc : RealCharacter H χ) (ho : OrbitTest L ⊤ 1)
    (hs : ∀ v : V, ∃ g : H, L.act g v = v ∧ χ g ≠ 0)
    (hz : ∃ z : H, 0 < χ z ∧ ∀ g : H, Commute z g)
    (R : Type) [CommRing R] :
    HomSigma (ProductGroup L) R (fun g => χ g.right) 1 := by sorry
theorem sigma_one_formula [Infinite X] [Group.FG U] (A : OrderAction U X)
    (hp : Oligo (Set.range A.go)) (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
    (w : Fin d → ℝ) (hw : w ≠ 0) :
    HomSigma (Ambient A d) R (realLift A w) 1 ↔
      ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v := by sorry
theorem dyadic_kernel_fg (hd : 0 < d) {v : Vec d} (hv : Primitive v) :
    Group.FG (character DyadicAction.action v).ker ↔ 1 < weight v := by sorry
theorem dyadic_sigma_one (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
    (w : Fin d → ℝ) (hw : w ≠ 0) :
    HomSigma (Ambient DyadicAction.action d) R (realLift DyadicAction.action w) 1 ↔
      ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v := by sorry
theorem sharp_second_degree (R : Type) [CommRing R] [Nontrivial R] :
    Group.FG (character DyadicAction.action (slope 1)).ker ∧
    TypeFP (character DyadicAction.action (slope 1)).ker R 1 ∧
    ¬ TypeFP (character DyadicAction.action (slope 1)).ker R 2 ∧
    HomSigma (Ambient DyadicAction.action 2) R (sigmaPath DyadicAction.action 1) 1 ∧
    ¬ HomSigma (Ambient DyadicAction.action 2) R (sigmaPath DyadicAction.action 1) 2 := by sorry
theorem fp_zero (J : Type) [Monoid J] (R : Type) [CommRing R] : TypeFP J R 0 := by sorry
theorem first_two_drops (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : n ≤ 1) :
    {χ | HomSigma (Ambient DyadicAction.action 2) R χ (n+1)} ⊂
      {χ | HomSigma (Ambient DyadicAction.action 2) R χ n} := by sorry
theorem first_two_lengths (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : n ≤ 1) :
    TypeFP (character DyadicAction.action (slope n)).ker R n ∧
      ¬ TypeFP (character DyadicAction.action (slope n)).ker R (n+1) := by sorry

section
variable {J : Type} [Group J] (χ : J →* Multiplicative ℤ)
theorem fg_ker_iff_fp_one (hχ : Surjective χ) (R : Type) [CommRing R] [Nontrivial R] :
    Group.FG χ.ker ↔ TypeFP (positive χ) R 1 ∧ TypeFP (positive χ⁻¹) R 1 := by sorry
end
theorem discrete_hom_sigma_one {J : Type} [Group J] (χ : J →* Multiplicative ℤ)
    (hχ : Surjective χ) (R : Type) [CommRing R] [Nontrivial R] :
    TypeFP χ.ker R 1 ↔ HomSigma J R (fun g => ((χ g).toAdd : ℝ)) 1 ∧
      HomSigma J R (fun g => -((χ g).toAdd : ℝ)) 1 := by sorry
end Resolution
theorem translation_split (A : OrderAction U X) (d : ℕ) :
    ∃ (π : Ambient A d →* Multiplicative (Vec d)) (s : Multiplicative (Vec d) →* Ambient A d),
      (∀ x, π (s x) = x) ∧ (∀ g, (π g).toAdd = Z g.right) := by sorry
theorem extra_character [Nonempty X] (A : OrderAction U X) (hd : 0 < d) :
    ∃ χ : Ambient A d → ℝ, RealCharacter _ χ ∧ ∀ w : Fin d → ℝ, χ ≠ realLift A w := by sorry

namespace Circle
open DyadicAction Resolution Bar
theorem T_generators : ∃ a b c : T, Subgroup.closure ({a,b,c} : Set T) = ⊤ := by sorry
theorem T_fg : Group.FG T := by sorry
theorem no_lift_character (χ : T → ℝ) (h : ∀ x y, χ (x*y) = χ x + χ y)
    (x : T) : χ x = 0 := by sorry
theorem typeFP_equiv {J K : Type} [Monoid J] [Monoid K] (e : J ≃* K)
    {R : Type} [CommRing R] {n : ℕ} : TypeFP J R n ↔ TypeFP K R n := by sorry
theorem proper_family_transfer {J : Type} [Group J]
    (χ : ℕ → J →* Multiplicative ℤ) (hs : ∀ n, Surjective (χ n)) :
    ∃ K : ℕ → Subgroup J, Injective K ∧
      ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
        Surjective f ∧ Nonempty (f.ker ≃* (χ n).ker) ∧
        (Group.FG f.ker ↔ Group.FG (χ n).ker) ∧
        (∀ m, TypeF f.ker m ↔ TypeF (χ n).ker m) ∧
        ∀ (R : Type) [CommRing R] (m : ℕ),
          (TypeFP f.ker R m ↔ TypeFP (χ n).ker R m) ∧
          (IndependentClasses f.ker R m ↔ IndependentClasses (χ n).ker R m) := by sorry
theorem rational_dense (hd : 0 < d) :
    Dense {w : Fin d → ℝ | ∃ v : Vec d, Primitive v ∧ OnRay w v} := by sorry
theorem irrational_dense (hd : 2 ≤ d) :
    Dense {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by sorry
theorem irrational_gdelta (d : ℕ) :
    IsGδ {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by sorry
theorem irrational_interior_empty (hd : 0 < d) :
    interior {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} = ∅ := by sorry
theorem irrational_not_open (hd : 2 ≤ d) :
    ¬ IsOpen {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by sorry

def positiveRays {I : Type} (p : (I → ℝ) → Prop) : Setoid {x // p x} where
  r x y := ∃ t : ℝ, 0 < t ∧ ∀ i, x.val i = t * y.val i
  iseqv := by
    constructor
    · exact fun x => ⟨1,one_pos,fun i => (one_mul _).symm⟩
    · rintro x y ⟨t,ht,h⟩
      exact ⟨t⁻¹,inv_pos.mpr ht,fun i => by rw [h,inv_mul_cancel_left₀ ht.ne']⟩
    · rintro x y z ⟨t,ht,h⟩ ⟨u,hu,k⟩
      exact ⟨t*u,mul_pos ht hu,fun i => by rw [h,k,mul_assoc]⟩
def realAt {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (w : Fin d → ℝ) (g : J) :=
  evalR w (p g).toAdd

def intAt {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (v : Vec d) :
    J →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (pair v (p g).toAdd)
  map_one' := by rw [map_one]; exact congrArg Multiplicative.ofAdd (pair_zero v)
  map_mul' g h := by rw [map_mul,toAdd_mul]; simp [pair,mul_add,sum_add_distrib]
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
theorem verified_extension (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p := by sorry
theorem betti_realization (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)) (A : Submodule ℝ (J → ℝ)),
      VerifiedPart p ∧ (∀ χ, χ ∈ A ↔ ∀ g h, χ (g*h) = χ g + χ h) ∧ Module.finrank ℝ A = d := by sorry
theorem intersection_thin (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        interior {w : Fin d → ℝ | ∀ m, HomSigma J R (realAt p w) m} = ∅ := by sorry
theorem verified_rank_two :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)), VerifiedPart p ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] (m : ℕ), m ≤ 1 →
        {χ | HomSigma J R χ (m+1)} ⊂ {χ | HomSigma J R χ m}) ∧
      ∃ K : ℕ → Subgroup J, Injective K ∧
        ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
          Surjective f ∧ Nonempty (f.ker ≃* (intAt p (slope n)).ker) ∧
          (Group.FG f.ker ↔ 0 < n) ∧ ∀ (R : Type) [CommRing R] [Nontrivial R],
            ¬ TypeFP f.ker R (n+1) := by sorry
/-- Type F in a fixed degree passes from a finite-index subgroup to
its ambient group. -/
def FIndexInput : Prop :=
  ∀ (J K : Type) [Group J] [Group K] (ι : J →* K), Injective ι → ι.range.index ≠ 0 →
    ∀ m, TypeF J m → TypeF K m

def SigmaIndexInput : Prop :=
  ∀ (J K : Type) [Group J] [Group K] (ι : J →* K),
    Injective ι → ι.range.index ≠ 0 → AllF K →
    ∀ (χ : K → ℝ), RealCharacter K χ → ∀ m,
      InSigma J (fun j => χ (ι j)) m → InSigma K χ m
def ComparisonInput : Prop :=
  ∀ (J : Type) [Group J] (m : ℕ) (R : Type) [CommRing R] [Nontrivial R],
    (TypeF J m → TypeFP J R m) ∧ (AllF J → ∀ χ, InSigma J χ m → HomSigma J R χ m)
def AllDegrees {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) : Prop :=
  AllF J ∧ (∀ v : Vec d, Primitive v → ∀ m, TypeF (intAt p v).ker m ↔ m < weight v) ∧
  ∀ (R : Type) [CommRing R] [Nontrivial R] (m : ℕ),
    (∀ D₀ : AddSubgroup (Vec d), (TypeF (D₀.toSubgroup.comap p) m ↔ Avoids D₀ m) ∧
      (TypeFP (D₀.toSubgroup.comap p) R m ↔ Avoids D₀ m)) ∧
    ∀ w : Fin d → ℝ, w ≠ 0 → (InSigma J (realAt p w) m ↔ HomSigma J R (realAt p w) m) ∧
      (HomSigma J R (realAt p w) m ↔ ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v)
theorem extension_formula (hd : 0 < d) (hb : BrownInput) (ht : AllF T)
    (km : GraphWreathInput) (ca : CentralActionInput) (fi : FIndexInput)
    (si : SigmaIndexInput) (cp : ComparisonInput) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧ AllDegrees p := by sorry
theorem full_reduction (hb : BrownInput) (ht : AllF T) (km : GraphWreathInput)
    (ca : CentralActionInput) (fi : FIndexInput) (si : SigmaIndexInput) (cp : ComparisonInput) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)),
      VerifiedPart p ∧ AllDegrees p ∧ ThreeProperties J := by sorry
end Circle

end
end Schesler
