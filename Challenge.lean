/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

open Finset Function

namespace Schesler

noncomputable section

/-! ## Lattice coordinates -/
variable {d : ℕ}

/-- The rank-d integral lattice, also used for covectors in the standard basis. -/
abbrev Vec (d : ℕ) := Fin d → ℤ

/-- The sum of absolute values of the coordinates. -/
def weight (v : Vec d) := ∑ j, (v j).natAbs

/-- The integral pairing of a covector with a lattice element. -/
def pair (v z : Vec d) := ∑ j, v j * z j

/-- A covector is primitive if it takes the value one. -/
def Primitive (v : Vec d) := ∃ z, pair v z = 1

/-- No nonzero covector of weight at most m annihilates the whole subgroup D. -/
def Avoids (D : AddSubgroup (Vec d)) (m : ℕ) : Prop :=
  ∀ v : Vec d, v ≠ 0 → weight v ≤ m → ∃ z ∈ D, pair v z ≠ 0

/-- Evaluation of a real covector on a lattice element. -/
def evalR (w : Fin d → ℝ) (z : Vec d) := ∑ j, w j * (z j : ℝ)

/-- Every integral covector vanishes at the origin. -/
theorem pair_zero (v : Vec d) : pair v 0 = 0 := by simp [pair]

/-- The real covector w is a positive multiple of the integral covector v. -/
def OnRay (w : Fin d → ℝ) (v : Vec d) :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, w i = t * (v i : ℝ)

/-! ## Geometric finiteness and the three questions -/

/-- A connected CW space with finite m-skeleton, fundamental group G and contractible cover. -/
def TypeF (G : Type) [Group G] (m : ℕ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (_ : ConnectedSpace Y) (cw : Topology.CWComplex (Set.univ : Set Y)),
    (∀ i ≤ m, Finite (cw.cell i)) ∧
    (∃ y : Y, Nonempty (FundamentalGroup Y y ≃* G)) ∧
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : ContractibleSpace E)
      (p : E → Y), Surjective p ∧ IsCoveringMap p

/-- Type F in every degree, allowing a different model in each degree. -/
def AllF (G : Type) [Group G] := ∀ m, TypeF G m

/-- An ambient group with a family of finite-index subgroups realizing every finiteness length. -/
def ProperFamily : Prop :=
  ∃ (G : Type) (_ : Group G), AllF G ∧ ∃ H : ℕ → Subgroup G, Injective H ∧
    ∀ n, (H n).index = n+2 ∧ H n ≠ ⊤ ∧ ∃ f : H n →* Multiplicative ℤ,
      Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1)

/-- A finite colouring with related monochromatic pairs. For an equivalence relation this means
finitely many classes. -/
def Few {A : Type} (r : A → A → Prop) : Prop :=
  ∃ k : ℕ, ∃ f : A → Fin k, ∀ a b, f a = f b → r a b

section Geometric
variable {Y : Type}

/-- A nonzero homomorphism into the additive reals. -/
def RealCharacter (G : Type) [Group G] (χ : G → ℝ) : Prop :=
  (∀ g h, χ (g*h) = χ g + χ h) ∧ ∃ g, χ g ≠ 0

/-- All spheres of dimension less than m in V contract in W. The spheres use the maximum norm. -/
def Fills [TopologicalSpace Y] (m : ℕ) (V W : Set Y) : Prop :=
  ∀ k : ℕ, k < m → ∀ f : ↥(Metric.sphere (0 : Fin (k+1) → ℝ) 1) → Y,
    Continuous f → (∀ x, f x ∈ V) →
    ∃ (y : Y) (h : unitInterval × ↥(Metric.sphere (0 : Fin (k+1) → ℝ) 1) → Y),
      Continuous h ∧ (∀ x, h (0,x) = f x) ∧ (∀ x, h (1,x) = y) ∧ ∀ p, h p ∈ W

/-- A free action by homeomorphisms with finite compact transporters and finitely many cell orbits
in each dimension. The action carries characteristic maps to characteristic maps with the same
parameters. -/
def FiniteCellAction (G : Type) [Group G] [TopologicalSpace Y]
    (cw : Topology.CWComplex (Set.univ : Set Y)) (r : G → Y → Y) : Prop :=
  (∀ y, r 1 y = y) ∧ (∀ a b y, r (a*b) y = r a (r b y)) ∧
  (∀ a, Continuous (r a)) ∧ (∀ a y, r a y = y → a = 1) ∧
  (∀ K : Set Y, IsCompact K → {a | ∃ y ∈ K, r a y ∈ K}.Finite) ∧
  (∀ a n (i : cw.cell n), ∃ j : cw.cell n, ∀ x ∈ Metric.closedBall 0 1,
    r a (cw.map n i x) = cw.map n j x) ∧
  (∀ n, Few (fun i j : cw.cell n => ∃ a, ∀ x ∈ Metric.closedBall 0 1,
    r a (cw.map n i x) = cw.map n j x))

/-- Geometric Sigma in degree m. For positive m, an equivariant height on an (m−1)-connected free
m-complex permits contractions above a common lower level for each starting level. Degree zero
contains all nonzero characters. -/
def InSigma (G : Type) [Group G] (χ : G → ℝ) (m : ℕ) : Prop :=
  RealCharacter G χ ∧ (m = 0 ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (cw : Topology.CWComplex (Set.univ : Set Y)) (r : G → Y → Y) (h : Y → ℝ),
      Nonempty Y ∧ (∀ i > m, IsEmpty (cw.cell i)) ∧
      Fills m (Set.univ : Set Y) Set.univ ∧ FiniteCellAction G cw r ∧
      Continuous h ∧ (∀ g y, h (r g y) = χ g + h y) ∧
      ∀ t : ℝ, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y})

/-- The intersection of all degrees is open among nonzero characters in the topology of pointwise
convergence. This set is invariant under positive scaling, so this tests openness in the ray
quotient. -/
def LimitOpen (G : Type) [Group G] : Prop :=
  ∃ s : Set (G → ℝ), IsOpen s ∧ ∀ χ, RealCharacter G χ → (χ ∈ s ↔ ∀ m, InSigma G χ m)

/-- One group of type F in all degrees has a drop after every degree and a non-open intersection.
For each n it has a subgroup of index n+2 mapping onto the integers with kernel of finiteness
length n. -/
def ThreeProperties (G : Type) [Group G] : Prop :=
  AllF G ∧ (∀ m, ∃ χ, InSigma G χ m ∧ ¬ InSigma G χ (m+1)) ∧ ¬ LimitOpen G ∧
    ∃ H : ℕ → Subgroup G, Injective H ∧
    ∀ n, (H n).index = n+2 ∧ H n ≠ ⊤ ∧ ∃ f : H n →* Multiplicative ℤ,
      Surjective f ∧ TypeF f.ker n ∧ ¬ TypeF f.ker (n+1)

end Geometric

/-! ## Homological finiteness -/
namespace Resolution

/-- The free R[G]-module of rank k, written as finite linear combinations of basis elements
indexed by G and a coordinate. -/
abbrev Free (G R : Type) [CommRing R] (k : ℕ) := (G × Fin k) →₀ R
variable {G R M : Type} [Monoid G] [CommRing R] [AddCommGroup M] [Module R M]

/-- Left translation on the G-coordinate of a free module. -/
def act {k : ℕ} (g : G) : Free G R k →ₗ[R] Free G R k :=
  Finsupp.lmapDomain R R fun i => (g * i.1, i.2)

/-- An equivariant surjection from a finite-rank free R[G]-module to the module with action ρ. -/
structure Cover (ρ : G → M →ₗ[R] M) where
  rank : ℕ
  proj : Free G R rank →ₗ[R] M
  onto : Surjective proj
  equiv : ∀ g x, proj (act g x) = ρ g (proj x)
variable {ρ : G → M →ₗ[R] M}

/-- The induced action on the kernel of a free presentation map. -/
def kerAct (p : Cover ρ) (g : G) : p.proj.ker →ₗ[R] p.proj.ker :=
  (act g).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [p.equiv, hx, map_zero]

/-- Finite free covers through degree n, starting with the given module and passing successively
to the kernel. -/
def finiteRes (G R : Type) [Monoid G] [CommRing R] :
    ℕ → (M : Type) → [AddCommGroup M] → [Module R M] → (G → M →ₗ[R] M) → Prop
  | 0, _, _, _, ρ => Nonempty (Cover ρ)
  | n+1, _, _, _, ρ => ∃ p : Cover ρ, finiteRes G R n p.proj.ker (kerAct p)

/-- Type FP over R through degree n, applied to the trivial module for the monoid G. -/
def TypeFP (G R : Type) [Monoid G] [CommRing R] (n : ℕ) : Prop :=
  finiteRes G R n R fun _ => LinearMap.id

/-- The submonoid on which a character is nonnegative. -/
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

/-- Homological Sigma in degree n over R, tested on the character submonoid. -/
def HomSigma (J R : Type) [Group J] [CommRing R] (χ : J → ℝ) (n : ℕ) : Prop :=
  ∃ hc : RealCharacter J χ, TypeFP (nonnegative χ hc) R n

end Resolution

/-! ## The full character space and the two conclusions -/
namespace Circle
open Resolution

/-- The equivalence relation of positive proportionality on functions satisfying p. -/
def positiveRays {I : Type} (p : (I → ℝ) → Prop) : Setoid {x // p x} where
  r x y := ∃ t : ℝ, 0 < t ∧ ∀ i, x.val i = t * y.val i
  iseqv := by
    constructor
    · exact fun x => ⟨1,one_pos,fun i => (one_mul _).symm⟩
    · rintro x y ⟨t,ht,h⟩
      exact ⟨t⁻¹,inv_pos.mpr ht,fun i => by rw [h,inv_mul_cancel_left₀ ht.ne']⟩
    · rintro x y z ⟨t,ht,h⟩ ⟨u,hu,k⟩
      exact ⟨t*u,mul_pos ht hu,fun i => by rw [h,k,mul_assoc]⟩

/-- Pullback of a real covector along the lattice quotient p. -/
def realAt {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (w : Fin d → ℝ) (g : J) :=
  evalR w (p g).toAdd

/-- Pullback of an integral covector along p. -/
def intAt {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (v : Vec d) :
    J →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (pair v (p g).toAdd)
  map_one' := by rw [map_one]; exact congrArg Multiplicative.ofAdd (pair_zero v)
  map_mul' g h := by
    rw [map_mul, toAdd_mul]
    apply congrArg Multiplicative.ofAdd
    exact (Finset.sum_congr rfl fun i _ => mul_add (v i) ((p g).toAdd i) ((p h).toAdd i)).trans
      Finset.sum_add_distrib

/-- Give the canonical submonoid instance a common name across module boundaries. -/
theorem subgroupMonoidClass (J : Type) [Group J] : SubmonoidClass (Subgroup J) J :=
  inferInstance

attribute [local instance 1200] subgroupMonoidClass

/-- The structural conclusions about J and p, including a splitting, an antipodal automorphism and
a homeomorphism on character spaces. The last clauses record the finite generation tests and
homological obstructions. -/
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

/-- The sharp finiteness and Sigma formulas in every degree. They hold for every additive subgroup
D₀ and every nonzero commutative coefficient ring R. -/
def AllDegrees {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) : Prop :=
  AllF J ∧ (∀ v : Vec d, Primitive v → ∀ m, TypeF (intAt p v).ker m ↔ m < weight v) ∧
  ∀ (R : Type) [CommRing R] [Nontrivial R] (m : ℕ),
    (∀ D₀ : AddSubgroup (Vec d), (TypeF (D₀.toSubgroup.comap p) m ↔ Avoids D₀ m) ∧
      (TypeFP (D₀.toSubgroup.comap p) R m ↔ Avoids D₀ m)) ∧
    ∀ w : Fin d → ℝ, w ≠ 0 → (InSigma J (realAt p w) m ↔ HomSigma J R (realAt p w) m) ∧
      (HomSigma J R (realAt p w) m ↔ ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v)

/-- For every positive rank d there is a torsion-free group of type F in all degrees
with a split quotient onto the rank-d lattice through which every real character factors.
A primitive direction drops out in the degree equal to its weight. The same lattice
pairing determines the finiteness properties of all subgroup preimages. -/
theorem extension_unconditional (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧ AllDegrees p :=
  by sorry

/-- One rank-two example simultaneously satisfies the formulas and answers all
three parts of Schesler's Problem 3.2 affirmatively. -/
theorem full_solution :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)),
      VerifiedPart p ∧ AllDegrees p ∧ ThreeProperties J :=
  by sorry

end Circle
end
end Schesler
