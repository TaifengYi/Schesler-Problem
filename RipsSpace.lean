module

public import RipsDefs
public import BrownSupport

@[expose] public section

namespace Schesler.Rips
noncomputable section
variable {G : Type} [Group G] {k : ℕ}
structure Colored (G : Type) (k : ℕ) where
  col : Fin k
  val : G

def ColorRel (S : Set G) (u v : Colored G k) : Prop :=
  u = v ∨ (u.col ≠ v.col ∧ u.val⁻¹ * v.val ∈ S ∧ v.val⁻¹ * u.val ∈ S)

def translate (g : G) (v : Colored G k) : Colored G k := ⟨v.col, g * v.val⟩
end
end Schesler.Rips
