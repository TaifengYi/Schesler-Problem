/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CheckedInputs
public import CubeAssemble

@[expose] public section


namespace Schesler
open DyadicAction Resolution

variable (cp : Circle.ComparisonInput)
include cp

/-- The fixed-cut examples already yield both finite-index formulations. -/
theorem fixed_cut_groups : SingleGroup ∧ ProperFamily :=
  concrete_reduction brown_input (graphWreath_of_sufficiency cp graph_wreath_sufficiency)

attribute [local instance] infinite_points

theorem fixed_cut_all {d : ℕ} (hd : 0 < d) : AllF (Ambient action d) := by
  have crit := artin_criterion (graphWreath_of_sufficiency cp graph_wreath_sufficiency)
  exact ambient_all action oligo (fun s => marked_all action s oligo
    (pointwise_all brown_input) crit) crit hd

/-- On the translation subspace of the fixed-cut model, direct homological
obstructions give the exclusions. This avoids needing a separate discrete
kernel criterion for the geometric invariants. -/
theorem fixed_cut_formula {d : ℕ} (hd : 0 < d)
    (R : Type) [CommRing R] [Nontrivial R] (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    (InSigma (Ambient action d) (realLift action w) m ↔
      HomSigma (Ambient action d) R (realLift action w) m) ∧
    (HomSigma (Ambient action d) R (realLift action w) m ↔
      ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v) := by
  have hall := fixed_cut_all cp hd
  have comp := (cp _ m R).2 hall (realLift action w)
  have neg := hom_sigma_necessary action R w m
  have pos (h : ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v) :
      InSigma (Ambient action d) (realLift action w) m := by
    have hv := (stabilizer_rays action hd w hw m).mpr h
    have ho : OrbitTest (arrows action d) ⊤ m := by
      have he : (⊤ : Subgroup (Actors action d)) = over action ⊤ := by
        ext
        exact iff_of_true trivial trivial
      rw [he,action_test action hd]
      exact all_translations oligo d m
    apply sigma_graph (arrows action d) (hall m) (real_coord_character action w hw) ho
    intro n hn a
    obtain ⟨b,hb,hz⟩ := central_witnesses action w hv n hn a
    exact ⟨b,hz,hb⟩
  exact ⟨⟨comp,pos ∘ neg⟩,⟨neg,comp ∘ pos⟩⟩

theorem fixed_cut_chart (x : ℝ) (m : ℕ) :
    InSigma (Ambient action 2) (sigmaPath action x) m ↔ x ∈ Chart action m := by
  let w : Fin 2 → ℝ := fun i => if i = 0 then x else 1
  have hw : w ≠ 0 := by
    intro e
    have := congrFun e 1
    simp [w] at this
  obtain ⟨h,h'⟩ := fixed_cut_formula cp (by decide : 0 < 2) ℤ w hw m
  exact (h.trans h').trans (stabilizer_rays action (by decide : 0 < 2) w hw m).symm

theorem fixed_cut_limit :
    {x : ℝ | ∀ m, InSigma (Ambient action 2) (sigmaPath action x) m} = {x | Irrational x} := by
  rw [← (chart_limit action).1]
  ext x
  rw [Set.mem_iInter]
  exact forall_congr' (fixed_cut_chart cp x)

/-- The same three properties also hold for the original dyadic fixed-cut
group. The continuous slope chart exhibits both the strict drops and the
failure of openness. -/
theorem fixed_cut_three : ThreeProperties (Ambient action 2) := by
  have km := graphWreath_of_sufficiency cp graph_wreath_sufficiency
  refine ⟨fixed_cut_all cp (by decide),fun m => ?_,?_,
    proper_in_ambient action oligo (pointwise_all brown_input) km⟩
  · by_contra h
    apply (chart_strict action m).2
    intro x hx
    apply (fixed_cut_chart cp x (m+1)).mp
    by_contra h'
    exact h ⟨sigmaPath action x,(fixed_cut_chart cp x m).mpr hx,h'⟩
  · rintro ⟨s,hs,hspec⟩
    have he : (⋂ m : ℕ, Chart action m) = sigmaPath action ⁻¹' s := by
      ext x
      rw [Set.mem_iInter,Set.mem_preimage,hspec _ (sigmaPath_character action x)]
      exact (forall_congr' (fixed_cut_chart cp x)).symm
    apply (chart_limit action).2.2.2
    rw [he]
    exact hs.preimage (continuous_sigmaPath action)

end Schesler
