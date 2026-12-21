/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution
public import DegreeOne

@[expose] public section

/-!
# The character argument in Section 9

Use the vanishing theorem for the lift group directly, before using the
reflection involution on the lamps. This factors characters by the route
of the paper without assuming a factorisation theorem for the final group.
-/

namespace Schesler.Circle.Short

noncomputable section
open Function Finset Resolution

variable {d : ℕ}

/-- The part proved by the three translation identities. -/
def KillsLifts : Prop :=
  ∀ χ : T → ℝ, (∀ x y, χ (x*y) = χ x + χ y) → ∀ x, χ x = 0

open SemidirectProduct

/-- A transitive orbit of lamps has a common character value, which
the first screw motion identifies with its negative. -/
private theorem kill_lamps (kill : KillsLifts)
    (c : ActorsC d → ℝ) (h : ∀ g k, c (g*k) = c g + c k)
    (hf : ∀ g, c (flipAct g) = c g) (g : ActorsC d) : c g = c (1,g.2) := by
  let R (t : T) : ActorsC d := (inr t,1)
  let L (b : CX →₀ ℤ) : ActorsC d := (inl (Multiplicative.ofAdd b),1)
  have hr : ∀ t, c (R t) = 0 := kill (fun t => c (R t)) (by
    intro a b
    have H : R (a*b) = R a * R b := by simp only [R,Prod.mk_mul_mk,map_mul,one_mul]
    rw [H,h])
  have hl (a b : CX →₀ ℤ) : L (a+b) = L a * L b := by
    change (inl (Multiplicative.ofAdd a * Multiplicative.ofAdd b),1) = _
    simp only [L,Prod.mk_mul_mk,map_mul,one_mul]
  have ho : c (L 0) = 0 := by
    have he := h 1 1
    rw [one_mul] at he
    change c 1 = 0
    linarith
  have common (x y : CX) (n : ℤ) :
      c (L (Finsupp.single y n)) = c (L (Finsupp.single x n)) := by
    obtain ⟨t,ht⟩ := transitive x y
    have hk : gaugeAction t (Multiplicative.ofAdd (Finsupp.single x n)) =
        Multiplicative.ofAdd (Finsupp.single y n) := by
      change Multiplicative.ofAdd (Finsupp.domCongr (act t) (Finsupp.single x n)) = _
      rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,ht]
    have he : L (Finsupp.single y n) = R t * L (Finsupp.single x n) * R t⁻¹ := by
      simp only [R,L,Prod.mk_mul_mk,one_mul,← inl_aut,hk]
    rw [he,h,h,hr,hr,zero_add,add_zero]
  have hs (x : CX) (n : ℤ) : c (L (Finsupp.single x n)) = 0 := by
    let b := Finsupp.single (negC x) n
    have he : flipAct (L (Finsupp.single x n)) = L (-b) := by
      refine Prod.ext (SemidirectProduct.ext ?_ (map_one reflect)) rfl
      change (Multiplicative.ofAdd (Finsupp.domCongr negC (Finsupp.single x n)))⁻¹ = _
      rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single]
      rfl
    have hz := h (L (-b)) (L b)
    rw [←hl,neg_add_cancel,ho,←he,hf] at hz
    have hb : c (L b) = c (L (Finsupp.single x n)) := common x _ n
    linarith
  have hz (a : CX →₀ ℤ) : c (L a) = 0 := by
    induction a using Finsupp.induction with
    | zero => exact ho
    | single_add x n b _ _ ih => rw [hl,h,hs,ih,zero_add]
  have he : L g.1.left.toAdd * R g.1.right * (1,g.2) = g := by
    simp only [L,R,Prod.mk_mul_mk,one_mul,mul_one]
    exact Prod.ext (inl_left_mul_inr_right g.1) rfl
  exact (congrArg c he).symm.trans (by rw [h,h,hz,hr,zero_add,zero_add])

/-- The affine group and the Artin group contribute no characters. We
are left with the two actions on the lamps and the split lattice. -/
theorem factor (kill : KillsLifts) (χ : G d → ℝ) (h : ∀ g k, χ (g*k) = χ g + χ k)
    (g : G d) : χ g = χ (embed d (project d g)) := by
  have hq : ∀ q : Q, χ (inr q) = 0 :=
    Q_vanish (fun q => χ (inr q)) (fun a b => by rw [map_mul,h])
  let c (p : P d) := χ (inl p)
  have hc (a b : P d) : c (a*b) = c a + c b := by unfold c; rw [map_mul,h]
  have hinv (q : Q) (p : P d) : c (holAction d q p) = c p := by
    unfold c
    rw [inl_aut,h,h,hq,hq,zero_add,add_zero]
  have hz : c 1 = 0 := by have he := hc 1 1; rw [one_mul] at he; linarith
  let a : RAAG (circleGraph d) →* Multiplicative ℝ :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (c (inl x))) (by
      intro x y
      rw [map_mul,hc]
      rfl)
  have ha : a = 1 := by
    apply PresentedGroup.ext
    intro v
    change Multiplicative.ofAdd (c (inl (letter (circleGraph d) v))) = 1
    have hb := hinv screwB (inl (letter (circleGraph d) v))
    rw [holAction,MonoidHom.comp_apply,hol_screwB,pairAction_B_letter] at hb
    have he := hc (inl (letter (circleGraph d) v))⁻¹ (inl (letter (circleGraph d) v))
    rw [inv_mul_cancel,hz,hb] at he
    exact Multiplicative.toAdd.injective (show c (inl (letter (circleGraph d) v)) = 0 by linarith)
  have van (x : RAAG (circleGraph d)) : c (inl x) = 0 :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun ha x)
  have hα (u : ActorsC d) : c (inr (flipAct u)) = c (inr u) := by
    have hu := hinv screwA (inr u)
    rw [holAction,MonoidHom.comp_apply,hol_screwA,pairAction_A_inr] at hu
    exact hu
  calc
    χ g = χ (inl g.left * inr g.right) := by rw [inl_left_mul_inr_right]
    _ = c g.left := by rw [h,hq,add_zero]
    _ = c (inl g.left.left * inr g.left.right) := by rw [inl_left_mul_inr_right]
    _ = c (inr g.left.right) := by rw [hc,van,zero_add]
    _ = _ := kill_lamps kill (fun u => c (inr u)) (fun x y => by rw [map_mul,hc]) hα g.left.right

theorem full_character (kill : KillsLifts) (χ : G d → ℝ) (h : ∀ g k, χ (g*k) = χ g + χ k) :
    ∃! f : Vec d →+ ℝ, ∀ g, χ g = f (project d g).toAdd := by
  let f : Vec d →+ ℝ := AddMonoidHom.mk' (fun z => χ (embed d (Multiplicative.ofAdd z)))
    (by intro x y; rw [ofAdd_add,map_mul,h])
  refine ⟨f,factor kill χ h,?_⟩
  intro u hu
  apply AddMonoidHom.ext
  exact fun x => (hu (embed d (Multiplicative.ofAdd x))).symm

/-- Evaluate the factor on a basis and expand a general lattice element. -/
theorem recover (kill : KillsLifts) (χ : G d → ℝ) (h : ∀ g k, χ (g*k) = χ g + χ k) :
    pull (onBasis χ) = χ := by
  obtain ⟨f,hf,_⟩ := full_character kill χ h
  have basis (i : Fin d) : onBasis χ i = f (step (i,false)) := hf (embed d _)
  funext g
  let z := (project d g).toAdd
  have he : ∑ i : Fin d, z i • step (i,false) = z := by
    funext j
    simp [Finset.sum_apply,step,mul_ite]
  apply Eq.symm
  calc
    χ g = f z := hf g
    _ = f (∑ i : Fin d, z i • step (i,false)) := congrArg f he.symm
    _ = pull (onBasis χ) g := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_zsmul,zsmul_eq_mul,mul_comm,basis]

/-- Pullback is a homeomorphism, also at zero. -/
def coordinates (kill : KillsLifts) (d : ℕ) : (Fin d → ℝ) ≃ₜ realCharacterSpace d where
  toFun w := ⟨pull w,by
    intro g k
    simp [pull,evalR,toAdd_mul,mul_add,sum_add_distrib]⟩
  invFun χ := onBasis χ.val
  left_inv := onBasis_pull
  right_inv χ := Subtype.ext (recover kill χ.val χ.property)
  continuous_toFun := (continuous_pull d).subtype_mk _
  continuous_invFun := (continuous_onBasis d).comp continuous_subtypeVal

theorem coordinates_apply (kill : KillsLifts) (w : Fin d → ℝ) (g : G d) :
    (coordinates kill d w).val g = evalR w (project d g).toAdd := rfl

theorem character_sphere (kill : KillsLifts) (χ : G d → ℝ) :
    RealCharacter _ χ ↔ ∃! w : Fin d → ℝ, w ≠ 0 ∧ χ = pull w := by
  constructor
  · intro hc
    have hr := recover kill χ hc.1
    refine ⟨onBasis χ,⟨(pull_iff _).mp (hr.symm ▸ hc),hr.symm⟩,?_⟩
    exact fun v hv => (onBasis_pull v).symm.trans (congrArg onBasis hv.2.symm)
  · rintro ⟨w,⟨hw,rfl⟩,_⟩
    exact pull_real w hw

def punctured (kill : KillsLifts) (d : ℕ) :
    {w : Fin d → ℝ // w ≠ 0} ≃ₜ {χ : G d → ℝ // RealCharacter _ χ} where
  toFun w := ⟨pull w.val,pull_real _ w.property⟩
  invFun χ := ⟨onBasis χ.val, (pull_iff _).mp (by rw [recover kill χ.val χ.property.1]; exact χ.property)⟩
  left_inv w := Subtype.ext (onBasis_pull w.val)
  right_inv χ := Subtype.ext (recover kill χ.val χ.property.1)
  continuous_toFun := ((continuous_pull d).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_onBasis d).comp continuous_subtypeVal).subtype_mk _

/-- The coordinate homeomorphism respects positive proportionality. -/
def rays (kill : KillsLifts) (d : ℕ) :
    Quotient (covectorRays d) ≃ₜ Quotient (characterRays d) where
  toEquiv := Quotient.congr (punctured kill d).toEquiv (fun u v =>
    exists_congr fun t => and_congr_right fun _ => (pull_scale_iff u.val v.val t).symm)
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp (punctured kill d).continuous
  continuous_invFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp (punctured kill d).symm.continuous

/-- Bundle the character statement with the finiteness consequences of
the two formulas. The kernel test follows by taking the perpendicular lattice. -/
theorem properties (kill : KillsLifts) (_hd : 0 < d)
    (hf : AllDegrees (project d)) : VerifiedPart (project d) := by
  refine ⟨(typeF_one_iff _).mp (hf.1 1),G_torsion_free,⟨embed d,split_project⟩,
    antipodal d,full_character kill,character_sphere kill,⟨punctured kill d,fun _ => rfl⟩,
    ⟨(rays kill d).symm.trans (covectorSphereHomeomorph d)⟩,
    fun v hv => ⟨integral_onto v hv,(typeF_one_iff _).symm.trans (hf.2.1 v hv 1)⟩,
    fun R _ _ => ⟨fun D m => ((hf.2.2 R m).1 D).2.mp,?_,
      fun w hw => ((hf.2.2 R 1).2 w hw).2,?_⟩⟩
  · intro v hv
    change ¬ TypeFP (integral v).ker R (weight v)
    rw [← overG_perp]
    intro ht
    have ne : v ≠ 0 := by
      obtain ⟨z,hz⟩ := hv
      rintro rfl
      simp [pair] at hz
    obtain ⟨z,hz,hz'⟩ := ((hf.2.2 R (weight v)).1 (perp v)).2.mp ht v ne le_rfl
    exact hz' hz
  · intro w m hs
    exact ((hf.2.2 R m).2 w ((pull_iff w).mp hs.choose)).2.mp hs

end
end Schesler.Circle.Short
