/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CircleActionF
public import CircleQuotient
public import ShortExtension

@[expose] public section

/-!
# Lemma 6 via the central extension of Thompson's circle group

The argument first treats the quotient using nonempty marked sets.
It then pulls a free model for that quotient back to the lift group.
-/

namespace Schesler.Circle.Thompson

/-- Brown's finiteness property for the circle group follows from the
interval result applied separately to the complementary arcs. -/
theorem base_allF : AllF Base := by
  let : Nonempty CX := ⟨pt 0⟩
  exact PermLamps.allF_of_oligo circle tuple_orbits (marked_all brown_input)

/-- The kernel of the action on the circle has type F in every degree. -/
theorem deck_allF : AllF proj.ker :=
  fun m => typeF_equiv deckEquiv (allF_integer m)

/-- Apply extension closure to the central extension by integer shifts. -/
theorem lift_via_extension : AllF T :=
  allF_of_extension proj proj_surjective deck_allF base_allF

end Schesler.Circle.Thompson
