/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import GraphNecessary
public import FPAscent

@[expose] public section

open Finset
namespace Schesler.Circle
open Resolution DyadicAction

variable {d : ℕ}

/-- The negative direction of the subgroup formula. Restrict the resolution
to the index-four subgroup, where the extra translation lattice acts
trivially on the graph. The clique obstruction gives the orbit bound, so
no short nonzero integral covector can kill the translation subgroup. -/
theorem overG_avoids_short (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
    (D : AddSubgroup (Vec d)) (m : ℕ) (hf : TypeFP (overG D) R m) : Avoids D m := by
  have hj := (typeFP_expandedOver_iff D).mpr hf
  have ho := orbitTest_preimage_of_typeFP (expanded (circleGraph d)) ((circleOver D).prod ⊤) hj
  apply (circle_threshold hd D m).mp
  intro n hn
  obtain ⟨k,c,hc⟩ := ho n hn
  refine ⟨k,c,fun a b hab => ?_⟩
  obtain ⟨g,hg,he⟩ := hc a b hab
  exact ⟨g.1,hg.1,he⟩

/-- Apply the subgroup obstruction to the perpendicular lattice. -/
theorem integral_not_fp_short (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
    (v : Vec d) (hv : Primitive v) : ¬ TypeFP (integral v).ker R (weight v) := by
  rw [← overG_perp]
  intro hf
  have hv0 : v ≠ 0 := by
    obtain ⟨z,hz⟩ := hv
    rintro rfl
    simp [pair] at hz
  obtain ⟨x,hx,h⟩ := overG_avoids_short hd R (perp v) (weight v) hf v hv0 le_rfl
  exact h hx

/-- A pullback in homological Sigma is nonzero on every relevant
pointwise clique stabiliser. Restriction through the index-four subgroup
uses a transversal of height zero, so it works for the positive monoids. -/
theorem pull_stabilisers_short (R : Type) [CommRing R] [Nontrivial R]
    (w : Fin d → ℝ) (m : ℕ) (hs : HomSigma (G d) R (pull w) m) :
    ∀ n ≤ m, ∀ a : Cliques (circleGraph d) n,
      ∃ g : pointFix (circleGraph d) ⊤ a.val, evalR w g.val.2.toAdd ≠ 0 := by
  have hw := (pull_iff w).mp hs.choose
  have hj := (homSigma_expanded_iff w hw).mpr hs
  have ho := graph_homSigma_necessary (expanded (circleGraph d))
    (fun g => evalR w g.1.2.toAdd) hj
  intro n hn a
  obtain ⟨g,hg⟩ := ho.2 n hn a
  exact ⟨⟨g.val.1,trivial,g.property.2⟩,hg⟩

/-- The central lifts of the stabiliser translations convert the orbit
obstruction into exclusion of all short primitive rays. -/
theorem pull_necessary_short (hd : 0 < d) (R : Type) [CommRing R] [Nontrivial R]
    (w : Fin d → ℝ) (m : ℕ) (hs : HomSigma (G d) R (pull w) m) :
    ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by
  apply (circle_central_rays hd w ((pull_iff w).mp hs.choose) m).mp
  intro n hn a
  obtain ⟨g,hg⟩ := pull_stabilisers_short R w m hs n hn a
  obtain ⟨b,hb,hc⟩ := central_circle_rep a.val g
  have hnz : evalR w b.val.2.toAdd ≠ 0 := by rw [hb]; exact hg
  rcases lt_or_gt_of_ne hnz with h|h
  · refine ⟨b⁻¹,fun t => (hc t).inv_left,?_⟩
    change 0 < evalR w (-b.val.2.toAdd)
    simpa [evalR,sum_neg_distrib] using neg_pos.mpr h
  · exact ⟨b,hc,h⟩

/-- The character with coordinates `(n,1)` witnesses both drops at the
same degree. Any other integral representative of this ray has second
coordinate of absolute value at least one, hence weight at least `n+1`. -/
theorem slope_drop_short (form : AllDegrees (project 2))
    (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) :
    let χ := pull (fun i : Fin 2 => if i = 0 then (n : ℝ) else 1)
    InSigma (G 2) χ n ∧ ¬ InSigma (G 2) χ (n+1) ∧
    HomSigma (G 2) R χ n ∧ ¬ HomSigma (G 2) R χ (n+1) := by
  let w := fun i : Fin 2 => if i = 0 then (n : ℝ) else 1
  obtain ⟨cn,hn⟩ := (form.2.2 R n).2 w (slope_nonzero n)
  obtain ⟨cs,hs⟩ := (form.2.2 R (n+1)).2 w (slope_nonzero n)
  have hp : HomSigma (G 2) R (pull w) n := by
    apply hn.mpr
    rintro v _ hv ⟨t,_,he⟩
    have h₀ : (n : ℝ) = t * v 0 := by simpa [w] using he 0
    have h₁ : (1 : ℝ) = t * v 1 := by simpa [w] using he 1
    have hne : v 1 ≠ 0 := fun h => by simp [h] at h₁
    have hmul : (n : ℤ) * v 1 = v 0 := by
      have h : (n : ℝ) * v 1 = v 0 := by rw [h₀,mul_right_comm,← h₁,one_mul]
      exact_mod_cast h
    rw [weight,Fin.sum_univ_two,← hmul,Int.natAbs_mul,Int.natAbs_natCast] at hv
    have hpos := Int.natAbs_pos.mpr hne
    have := Nat.le_mul_of_pos_right n hpos
    omega
  have hneg : ¬ HomSigma (G 2) R (pull w) (n+1) := by
    intro h
    have hv : Primitive (slope n) := ⟨step (1,false),by simp [pair,step,slope]⟩
    have hw : weight (slope n) = n+1 := by simp [weight,Fin.sum_univ_two,slope]
    exact hs.mp h (slope n) hv hw.le ⟨1,one_pos,fun i => by simp [w,slope]⟩
  exact ⟨cn.mpr hp,fun h => hneg (cs.mp h),hp,hneg⟩

/-- On the continuous affine chart the surviving characters are precisely
those with irrational first coordinate. -/
theorem limit_pull_short (form : AllDegrees (project 2)) (x : ℝ) :
    (∀ m, InSigma (G 2) (pull (fun i : Fin 2 => if i = 0 then x else 1)) m) ↔
    Irrational x := by
  let : Infinite Points := infinite_points
  have chart (m : ℕ) :
      InSigma (G 2) (pull (fun i : Fin 2 => if i = 0 then x else 1)) m ↔ x ∈ Chart action m := by
    obtain ⟨h,h'⟩ := (form.2.2 ℤ m).2 _ (slope_nonzero x)
    exact (h.trans h').trans (stabilizer_rays action (by decide : 0 < 2) _ (slope_nonzero x) m).symm
  rw [forall_congr' chart,← Set.mem_iInter,(chart_limit action).1]
  rfl

/-- Corollary 2 directly from the degree formulas. The finite covers are
obtained by division by `n+2`, so their kernels have the same finiteness
degrees as the kernels in the original group. -/
theorem same_group_short (form : AllDegrees (project 2)) : ThreeProperties (G 2) := by
  refine ⟨form.1,fun n => ?_,?_,?_⟩
  · obtain ⟨hp,hn,_⟩ := slope_drop_short form ℤ n
    exact ⟨_,hp,hn⟩
  · rintro ⟨s,hs,hspec⟩
    let line (x : ℝ) := pull (fun i : Fin 2 => if i = 0 then x else 1)
    have hline : Continuous line := (continuous_pull 2).comp (show Continuous
        (fun x : ℝ => fun i : Fin 2 => if i = 0 then x else (1:ℝ)) by
      apply continuous_pi
      intro i
      by_cases hi : i = 0
      · simp only [hi,ite_true]
        exact continuous_id
      · simp [hi,continuous_const])
    have he : line ⁻¹' s = {x : ℝ | Irrational x} := by
      ext x
      exact (hspec _ (pull_real _ (slope_nonzero x))).trans (limit_pull_short form x)
    have ho := hs.preimage hline
    rw [he] at ho
    have hd : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
    have hi : interior {x : ℝ | Irrational x} = ∅ := hd.interior_compl
    rw [ho.interior_eq] at hi
    exact (Set.ne_empty_iff_nonempty.mpr ⟨_,irrational_sqrt_two⟩) hi
  · have hv (n : ℕ) : Primitive (slope n) := ⟨step (1,false),by simp [pair,step,slope]⟩
    choose K hK using fun n => finite_cover (integral (slope n)) (integral_onto _ (hv n)) n
    refine ⟨K,?_,fun n => ?_⟩
    · intro i j he
      have hi := (hK i).1
      rw [he,(hK j).1] at hi
      omega
    obtain ⟨hi,hne,f,hf,⟨e⟩⟩ := hK n
    have hw : weight (slope n) = n+1 := by simp [weight,Fin.sum_univ_two,slope]
    refine ⟨hi,hne,f,hf,typeF_equiv e.symm ((form.2.1 _ (hv n) _).mpr (by omega)),fun h => ?_⟩
    have := (form.2.1 _ (hv n) _).mp (typeF_equiv e h)
    omega

end Schesler.Circle
