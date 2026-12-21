module

public import WallBasic
public import BrownMatchingBase

@[expose] public section


open Finset
namespace Schesler.Wall
noncomputable section
open scoped Classical
variable {H V : Type} [Group H] (L : GraphAction H V)

def Compatible (s : Finset (V × Bool)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → L.edge a.1 b.1

def word (s : Finset (V × Bool)) : RAAG L := (s.toList.map (step L)).prod
def box (x : RAAG L) (s : Finset (V × Bool)) : Finset (RAAG L) :=
  s.powerset.image (fun t => x * word L t)
def IsBox (m : ℕ) (C : Finset (RAAG L)) : Prop :=
  ∃ (x : RAAG L) (s : Finset (V × Bool)), Compatible L s ∧ s.card ≤ m ∧ C = box L x s
def Faces (m : ℕ) (C D : Finset (RAAG L)) : Prop :=
  IsBox L m C ∧ IsBox L m D ∧ (C ⊆ D ∨ D ⊆ C)

end
end Schesler.Wall
