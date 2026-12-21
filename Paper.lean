/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.

Companion to Strict descent of the BNSR invariants in every degree.
Build Geometry first, then run lake env lean Paper.lean from the project root.
-/
module

public import Geometry

@[expose] public section


noncomputable section
namespace Schesler.Paper

open Circle Resolution DyadicAction
open scoped Classical

variable {d : ℕ}

/-- A weight attained by a nonzero integral covector annihilating D. -/
def attained (D : AddSubgroup (Vec d)) (s : ℕ) : Prop :=
  ∃ v : Vec d, v ≠ 0 ∧ weight v = s ∧ ∀ z ∈ D, pair v z = 0

/-- The minimum in Theorem 1, with infinity for the empty set. -/
def q (D : AddSubgroup (Vec d)) : WithTop ℕ :=
  if h : ∃ s, attained D s then ↑(Nat.find h) else ⊤

theorem below_q (D : AddSubgroup (Vec d)) (m : ℕ) :
    (m : WithTop ℕ) < q D ↔ Avoids D m := by
  unfold q
  split
  next h =>
    suffices this : m < Nat.find h ↔ Avoids D m from WithTop.coe_lt_coe.trans this
    constructor
    · intro lt v hv hle
      by_contra! hn
      exact (Nat.not_le_of_lt lt) ((Nat.find_min' h ⟨v, hv, rfl, hn⟩).trans hle)
    · intro avoid
      obtain ⟨v, hv, hw, hz⟩ := Nat.find_spec h
      by_contra! hle
      obtain ⟨z, hD, hne⟩ := avoid v hv (hw.le.trans hle)
      exact hne (hz z hD)
  next h =>
    exact iff_of_true (WithTop.coe_lt_top _) (by
      intro v hv _
      by_contra! hn
      exact h ⟨weight v, v, hv, rfl, hn⟩)

/-- The full pointwise character space, including zero. -/
def coordinates (d : ℕ) : (Fin d → ℝ) ≃ₜ realCharacterSpace d where
  toEquiv := (characterLinearEquiv d).toEquiv
  continuous_toFun := (continuous_pull d).subtype_mk _
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact (continuous_apply (embed d (Multiplicative.ofAdd (step (i, false))))).comp
      continuous_subtypeVal

theorem coordinates_apply (w : Fin d → ℝ) (g : G d) :
    (coordinates d w).val g = evalR w (project d g).toAdd := rfl

variable (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
include hd

/-- Theorem 1, equation (1), at an arbitrary nonzero real covector. -/
theorem sigma_formula (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    (InSigma (G d) (pull w) m ↔ HomSigma (G d) R (pull w) m) ∧
    (HomSigma (G d) R (pull w) m ↔
      ∀ v : Vec d, Primitive v → weight v ≤ m →
        ¬ ∃ t : ℝ, 0 < t ∧ ∀ i, w i = t * (v i : ℝ)) :=
  ((all_degrees_unconditional hd).2.2 R m).2 w hw

/-- Theorem 1, equation (2), for every additive subgroup D, including zero. -/
theorem preimage_formula (D : AddSubgroup (Vec d)) (m : ℕ) :
    (TypeF (D.toSubgroup.comap (project d)) m ↔ (m : WithTop ℕ) < q D) ∧
    (TypeFP (D.toSubgroup.comap (project d)) R m ↔ (m : WithTop ℕ) < q D) := by
  rw [below_q]
  exact ((all_degrees_unconditional hd).2.2 R m).1 D

theorem primitive_kernel (v : Vec d) (hv : Primitive v) :
    Function.Surjective (integral v) ∧
    TypeF (integral v).ker (weight v - 1) ∧ ¬ TypeFP (integral v).ker R (weight v) := by
  have pos : 0 < weight v := by
    obtain ⟨z, hz⟩ := hv
    by_contra! h
    have hv0 : v = 0 := by
      funext i
      have hi : (v i).natAbs ≤ weight v :=
        Finset.single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hi.trans h))
    simp [hv0, pair] at hz
  exact ⟨integral_onto v hv,
    ((all_degrees_unconditional hd).2.1 v hv _).mpr (by omega), integral_not_fp R v hv⟩

/-- The intermediate group P_D in the cycle calculation, before the parity action. -/
theorem clique_formula (D : AddSubgroup (Vec d)) (m : ℕ) :
    let P := preimageGroup (circleGraph d) (circleOver D)
    (TypeF P m ↔ (m : WithTop ℕ) < q D) ∧
    (TypeFP P R m ↔ (m : WithTop ℕ) < q D) := by
  dsimp only
  rw [below_q]
  have hm := fun s => mark_all s circle_oligo (circleKeep_all brown_input lift_all graph_wreath)
    graph_wreath
  have h := circle_lattice_threshold graph_wreath hm hd D m
  exact ⟨h, fun hp => (circle_threshold hd D m).mp
    (orbitTest_preimage_of_typeFP (circleGraph d) (circleOver D) hp),
    fun a => (h.mpr a).typeFP R⟩

/-- The three-arrow example in section 3. -/
def triangle : Vec 2 := ![2, -1]

omit hd in
theorem three_arrows :
    TypeF (integral triangle).ker 2 ∧ ¬ TypeFP (integral triangle).ker R 3 := by
  have hp : Primitive triangle := by
    refine ⟨![1, 1], ?_⟩
    norm_num [pair, triangle, Fin.sum_univ_two]
  have h := (primitive_kernel (by decide : 0 < 2) R triangle hp).2
  have hw : weight triangle = 3 := by
    norm_num [weight, triangle, Fin.sum_univ_two]
  rw [hw] at h
  exact h

omit hd in
/-- Corollary 2, with one and the same group throughout. -/
theorem three_answers : ThreeProperties (G 2) := rank_two_solution

section
omit hd

/-- The offsets 1/4, 1/2 and 3/4 from the cut. -/
def arrowPattern : Pattern Points 2 3 :=
  let x : Points := ⟨powTwo (-2), by decide +kernel⟩
  let y : Points := ⟨powTwo (-1), by decide +kernel⟩
  let z : Points := ⟨1 - powTwo (-2), by decide +kernel⟩
  { j := 0
    x := ![x, y, z]
    y := ![y, z, x]
    c := ![(0, false), (1, true), (0, false)]
    tails := by unfold Function.Injective; decide +kernel
    heads := by unfold Function.Injective; decide +kernel
    ok := by unfold Allowed; decide
    closeColor := by decide +kernel
    uniqueClose := by decide +kernel }

/-- The labelled triangle at cut zero. -/
def triangleClique (k : Fin 3 → ℤ) : Cliques (circleGraph 2) 3 :=
  withCut (pt 0) (listClique action (arrowPattern, k))

/-- The values 0, 2 and 1 on the three successive tails, zero elsewhere. -/
def triangleGauge : CX →₀ ℤ :=
  Finsupp.mapDomain (point (pt 0) ∘ arrowPattern.x) (Finsupp.equivFunOnFinite.symm ![0, 2, 1])

theorem triangle_check :
    ClosedEdges arrowPattern.x arrowPattern.y Finset.univ ∧
    signature arrowPattern.c Finset.univ = triangle ∧
    ∀ i, moveArrow (⟨Multiplicative.ofAdd triangleGauge, 1⟩, 1)
      ((triangleClique ![2, -1, 4]).val i) = (triangleClique ![0, 0, 5]).val i := by
  have next (j : Fin 3) : arrowPattern.y j = arrowPattern.x (j + 1) := by fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold ClosedEdges; decide +kernel
  · funext i
    fin_cases i <;> norm_num [signature, Fin.sum_univ_three, arrowPattern, step, triangle]
  have values (i : Fin 3) :
      triangleGauge (point (pt 0) (arrowPattern.x i)) = ![0, 2, 1] i :=
    Finsupp.mapDomain_apply_of_injective ((point_inj _).comp arrowPattern.tails) _ _
  intro i
  refine Prod.ext (act_one _) (Arrow.ext rfl (local_one _ _) (local_one _ _) rfl ?_)
  change ![2, -1, 4] i + (triangleGauge (act 1 (point (pt 0) (arrowPattern.x i))) -
    triangleGauge (act 1 (point (pt 0) (arrowPattern.y i)))) +
    pair (step (arrowPattern.c i)) 0 = ![0, 0, 5] i
  rw [act_one, act_one, next, values, values, pair_zero]
  fin_cases i <;> decide

end

#print axioms triangle_check
#print axioms below_q
#print axioms coordinates
#print axioms coordinates_apply
#print axioms sigma_formula
#print axioms preimage_formula
#print axioms primitive_kernel
#print axioms clique_formula
#print axioms three_arrows
#print axioms three_answers

end Schesler.Paper
end
