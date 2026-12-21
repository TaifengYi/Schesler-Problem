/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import FixedCut
public import RipsComparison
public import FPAscent
public import CircleLiftShort
public import LiftEndpoints
public import CharacterShort
public import ShortObstruction

@[expose] public section


/-!
# The seven geometric inputs and the unconditional all-degree theorem

The definitions, including the geometric and homological finiteness conditions,
are the original ones in Solution. The proofs below use the finite-graph
reduction, the normal corner kernel, the comparison of resolutions, the
central extension of the circle group and the lifted endpoint tables.
No geometric premise is passed by the caller.
-/
namespace Schesler

open DyadicAction Resolution

/-- Proposition 3 uses the m-skeleton of the cubical complex, first
for a finite induced graph and then for the given graph. -/
theorem finite_support_fill : Short.CubeFilling := fun L m => Short.cube_fills L m

theorem flag_action : CentralActionInput := Short.central_action finite_support_fill

/-- Exact cyclic graph-wreath criterion. The reverse direction follows
by comparison and the clique obstruction over the integers. -/
theorem graph_wreath : GraphWreathInput :=
  graphWreath_of_sufficiency comparison_input (Short.graph_wreath_sufficiency finite_support_fill)

/-- All seven arguments of the original moving-cut reduction. -/
theorem seven_inputs :
    BrownInput ∧ AllF Circle.T ∧ GraphWreathInput ∧ CentralActionInput ∧
    Circle.FIndexInput ∧ Circle.SigmaIndexInput ∧ Circle.ComparisonInput :=
  ⟨brown_input, Circle.Thompson.lift_via_extension, graph_wreath, flag_action,
    f_index, sigma_index, comparison_input⟩

theorem fixed_cut_solution : ThreeProperties (Ambient action 2) :=
  fixed_cut_three comparison_input

theorem fixed_cut_families : SingleGroup ∧ ProperFamily :=
  fixed_cut_groups comparison_input

namespace Circle

variable {d : ℕ}

/-- The full formulas on the concrete group, for every positive rank. -/
theorem all_degrees_unconditional (hd : 0 < d) : AllDegrees (project d) := by
  have hm := fun s => mark_all s circle_oligo
    (circleKeep_all brown_input Thompson.lift_via_extension graph_wreath) graph_wreath
  have hf : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix (circleGraph d) ⊤ a) :=
    fun _ a => circle_stabilizers graph_wreath hm a
  have hall := G_all hd graph_wreath f_index hf
  refine ⟨hall,?_,fun R _ _ m => ⟨?_,?_⟩⟩
  · intro v hv m
    refine ⟨fun h => ?_,integral_typeF hd graph_wreath f_index v hv
      (fun _ a => circle_stabilizers_over graph_wreath hm _ a) m⟩
    exact lt_of_not_ge fun he => integral_not_fp_short hd ℤ v hv
      (typeFP_of_le he ((comparison_input (integral v).ker m ℤ).1 h))
  · intro D
    -- The two subgroup cases. The obstruction uses restriction to index four.
    have hp := circle_typeF hd graph_wreath f_index D
      (fun _ a => circle_stabilizers_over graph_wreath hm _ a) m
    have hfp := (comparison_input (overG D) m R).1
    have hn := overG_avoids_short hd R D m
    exact ⟨⟨hn ∘ hfp,hp⟩,⟨hn,hfp ∘ hp⟩⟩
  · intro w hw
    -- On rays the positive direction uses the centre of each flag stabiliser.
    -- The negative one applies the clique test to the nonnegative monoid.
    have hp := sigma_positive hd graph_wreath flag_action sigma_index hf hall w hw m
    have hfp := (comparison_input (G d) m R).2 hall (pull w)
    have hn := pull_necessary_short hd R w m
    exact ⟨⟨hfp,hp ∘ hn⟩,⟨hn,hfp ∘ hp⟩⟩

/-- The structural part of Theorem 1, using the endpoint-table calculation
to eliminate lift characters and the degree formulas for the kernel tests. -/
theorem manuscript_properties (hd : 0 < d) : VerifiedPart (project d) :=
  Short.properties Endpoints.no_lift_character hd (all_degrees_unconditional hd)

theorem extension_unconditional (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧ AllDegrees p :=
  ⟨G d,inferInstance,project d,manuscript_properties hd,all_degrees_unconditional hd⟩

theorem rank_two_solution : ThreeProperties (G 2) :=
  same_group_short (all_degrees_unconditional (by decide))

/-- The exact conclusion of full_reduction, with the seven premises discharged. -/
theorem full_solution :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)),
      VerifiedPart p ∧ AllDegrees p ∧ ThreeProperties J :=
  ⟨G 2,inferInstance,project 2,manuscript_properties (by decide),
    all_degrees_unconditional (by decide),rank_two_solution⟩

/-- Strict descent in every degree on the full character space of the same group. -/
theorem strict_descent (hd : 2 ≤ d) (R : Type) [CommRing R] [Nontrivial R] (m : ℕ) :
    {χ | InSigma (G d) χ (m+1)} ⊂ {χ | InSigma (G d) χ m} ∧
    {χ | HomSigma (G d) R χ (m+1)} ⊂ {χ | HomSigma (G d) R χ m} :=
  all_strict (project d) hd (manuscript_properties (by omega)) (all_degrees_unconditional (by omega)) R m

theorem missed_countable (hd : 0 < d) : (missed (G d)).Countable :=
  countable_missed (project d) (manuscript_properties hd) (all_degrees_unconditional hd)

open MeasureTheory in
theorem missed_null (hd : 0 < d) [MeasurableSpace (RaySpace (G d))]
    (μ : Measure (RaySpace (G d))) [NullSingletonClass μ] : μ (missed (G d)) = 0 :=
  limit_measure (project d) (manuscript_properties hd) (all_degrees_unconditional hd) μ

theorem both_dense (hd : 2 ≤ d) : Dense (missed (G d)) ∧ Dense (missed (G d))ᶜ :=
  ray_density (project d) hd (manuscript_properties (by omega)) (all_degrees_unconditional (by omega))

end Circle
end Schesler
