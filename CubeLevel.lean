module

public import CubeBase
public import BrownDelete

@[expose] public section

open Finset
namespace Schesler.Wall
noncomputable section
variable {H V : Type} [Group H] (L : GraphAction H V)

def Allowed (m : ℕ) (P : Finset (RAAG L) → Prop) (C D : Finset (RAAG L)) : Prop :=
  Faces L m C D ∧ P C ∧ P D

theorem allowed_symm (m : ℕ) (P : Finset (RAAG L) → Prop) (C D : Finset (RAAG L))
    (h : Allowed L m P C D) : Allowed L m P D C :=
  ⟨⟨h.1.2.1,h.1.1,h.1.2.2.symm⟩,h.2.2,h.2.1⟩

end
end Schesler.Wall
