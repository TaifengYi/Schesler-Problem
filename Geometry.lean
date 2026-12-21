/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import FixedCut
public import RipsComparison
public import FPAscent

@[expose] public section


/-!
# The seven geometric inputs and the unconditional all-degree theorem

The definitions, including the geometric and homological finiteness conditions,
are the original ones in Solution. The result specializes the original
reduction to seven theorems. No geometric premise is passed by the caller.
-/
namespace Schesler

open DyadicAction Resolution

/-- Exact cyclic graph-wreath criterion. The reverse direction follows
by comparison and the clique obstruction over the integers. -/
theorem graph_wreath : GraphWreathInput :=
  graphWreath_of_sufficiency comparison_input graph_wreath_sufficiency

/-- All seven arguments of the original moving-cut reduction. -/
theorem seven_inputs :
    BrownInput ∧ AllF Circle.T ∧ GraphWreathInput ∧ CentralActionInput ∧
    Circle.FIndexInput ∧ Circle.SigmaIndexInput ∧ Circle.ComparisonInput :=
  ⟨brown_input, Circle.lift_all, graph_wreath, central_action, f_index, sigma_index, comparison_input⟩

theorem fixed_cut_solution : ThreeProperties (Ambient action 2) :=
  fixed_cut_three comparison_input

theorem fixed_cut_families : SingleGroup ∧ ProperFamily :=
  fixed_cut_groups comparison_input

namespace Circle

variable {d : ℕ}

/-- The full formulas on the concrete group, for every positive rank. -/
theorem all_degrees_unconditional (hd : 0 < d) : AllDegrees (project d) :=
  all_degrees_formula hd brown_input lift_all graph_wreath central_action f_index sigma_index
    comparison_input

theorem extension_unconditional (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧ AllDegrees p :=
  ⟨G d,inferInstance,project d,properties hd,all_degrees_unconditional hd⟩

theorem rank_two_solution : ThreeProperties (G 2) :=
  same_group (all_degrees_unconditional (by decide))

/-- The exact conclusion of full_reduction, with the seven premises discharged. -/
theorem full_solution :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)),
      VerifiedPart p ∧ AllDegrees p ∧ ThreeProperties J :=
  full_reduction brown_input lift_all graph_wreath central_action f_index sigma_index comparison_input

/-- Strict descent in every degree on the full character space of the same group. -/
theorem strict_descent (hd : 2 ≤ d) (R : Type) [CommRing R] [Nontrivial R] (m : ℕ) :
    {χ | InSigma (G d) χ (m+1)} ⊂ {χ | InSigma (G d) χ m} ∧
    {χ | HomSigma (G d) R χ (m+1)} ⊂ {χ | HomSigma (G d) R χ m} :=
  all_strict (project d) hd (properties (by omega)) (all_degrees_unconditional (by omega)) R m

theorem missed_countable (hd : 0 < d) : (missed (G d)).Countable :=
  countable_missed (project d) (properties hd) (all_degrees_unconditional hd)

open MeasureTheory in
theorem missed_null (hd : 0 < d) [MeasurableSpace (RaySpace (G d))]
    (μ : Measure (RaySpace (G d))) [NullSingletonClass μ] : μ (missed (G d)) = 0 :=
  limit_measure (project d) (properties hd) (all_degrees_unconditional hd) μ

theorem both_dense (hd : 2 ≤ d) : Dense (missed (G d)) ∧ Dense (missed (G d))ᶜ :=
  ray_density (project d) hd (properties (by omega)) (all_degrees_unconditional (by omega))

end Circle
end Schesler
