module

public import RipsSpace

@[expose] public section

open Set
namespace Schesler.Rips
noncomputable section
variable {I : Type} [Fintype I]
def Face (l : List I) : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, x i ≠ 0 → i ∈ l}

def Region (E : I → I → Prop) (m : ℕ) : Set (I → ℝ) :=
  {x | ∃ l : List I, l.length ≤ m ∧ Small E l ∧ x ∈ Face l}

def Diagram {G : Type} [Group G] (M : Submonoid G) (S T : Set G) (m : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → M),
    let E := fun i j => Bounded M S (a i) (a j)
    ∃ (f : unitInterval × (I → ℝ) → M) (ε : ℝ) (b : M), 0 < ε ∧
      (∀ x ∈ Region E m, f (1,x) = b) ∧
      (∀ x ∈ Set.univ ×ˢ Region E m, ∀ y ∈ Set.univ ×ˢ Region E m,
        dist x y < ε → Bounded M T (f x) (f y)) ∧
      ∀ l : List I, l.length ≤ m → Small E l → ∀ x ∈ Face l, ∀ i ∈ l,
        Bounded M T (a i) (f (0,x)) ∧ Bounded M T (f (0,x)) (a i)
end
end Schesler.Rips
