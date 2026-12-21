module

public import Stage

@[expose] public section


open Metric Topology Set Function
namespace Schesler.Stage
noncomputable section

/-- A single free vertex orbit as the initial zero-dimensional stage. -/
theorem base (G : Type) [Group G] (m : ℕ) : ∃ X : Stage G m 0, X.Good := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let cw : CWComplex (univ : Set G) := CWComplex.OfDiscreteClosed IsDiscrete.univ isClosed_univ
  let X : Stage G m 0 := {
    E := G
    cw := cw
    r := (· * ·)
    one := one_mul
    mul := mul_assoc
    cont := fun _ => continuous_of_discreteTopology
    free := fun g x h => mul_right_cancel (h.trans (one_mul x).symm)
    cells := by
      intro g k i
      cases k with
      | zero =>
        change ↥(univ : Set G) at i
        refine ⟨(⟨g*i.val,mem_univ _⟩ : ↥(univ : Set G)),fun _ _ => rfl⟩
      | succ k => exact (show PEmpty from i).elim
    few := by
      intro k _
      refine ⟨1,fun _ => 0,?_⟩
      intro i j _
      cases k with
      | zero =>
        change ↥(univ : Set G) at i j
        exact ⟨j.val*i.val⁻¹,fun _ _ => inv_mul_cancel_right _ _⟩
      | succ k => exact (show PEmpty from i).elim
    dim := by
      intro k hk
      cases k with
      | zero => exact (lt_irrefl _ hk).elim
      | succ k => exact ⟨fun x => (show PEmpty from x).elim⟩
    ne := ⟨1⟩ }
  exact ⟨X,fun k hk => (Nat.not_lt_zero k hk).elim⟩

end
end Schesler.Stage
