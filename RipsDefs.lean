module

public import Solution

@[expose] public section

namespace Schesler.Rips
noncomputable section
variable {X Y : Type} {R : Type} [CommRing R]
abbrev Chain (X R : Type) [CommRing R] := List X →₀ R
def unit (l : List X) : Chain X R := Finsupp.single l 1
def cone (x : X) : Chain X R →ₗ[R] Chain X R := Finsupp.lmapDomain R R (List.cons x)
def bd : List X → Chain X R
  | [] => 0
  | x::l => unit l - cone x (bd l)
def d : Chain X R →ₗ[R] Chain X R := Finsupp.linearCombination R bd
def push (f : X → Y) : Chain X R →ₗ[R] Chain Y R := Finsupp.lmapDomain R R (List.map f)
def Small (E : X → X → Prop) (l : List X) := ∀ a ∈ l, ∀ b ∈ l, E a b
def Holds (P : List X → Prop) (c : Chain X R) := ∀ l ∈ c.support, P l
def Controlled (E : X → X → Prop) (n : ℕ) (c : Chain X R) :=
  Holds (fun l => l.length = n ∧ Small E l) c
def Bounded {G : Type} [Group G] (M : Submonoid G) (S : Set G) (x y : M) := (x.val)⁻¹ * y.val ∈ S
def Criterion {G : Type} [Group G] (M : Submonoid G) (R : Type) [CommRing R] (m : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ m → ∀ S : Set G, S.Finite → ∃ T : Set G, T.Finite ∧
    ∀ c : Chain M R, Controlled (Bounded M S) n c → d c = 0 →
    ∃ b : Chain M R, Controlled (Bounded M T) (n+1) b ∧ d b = c
end
end Schesler.Rips
