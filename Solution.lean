/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SolutionCore
@[expose] public section

open Finset Function

namespace Schesler

noncomputable section

section
variable {n m d : ℕ} {X U H V : Type} [LinearOrder X] [Group U] [Group H]

namespace Circle
open DyadicAction


/-- Recover the coordinates of a character by evaluation on the embedded
standard generators. -/
def onBasis (χ : G d → ℝ) (i : Fin d) : ℝ :=
  χ (embed d (Multiplicative.ofAdd (step (i,false))))

theorem onBasis_pull (w : Fin d → ℝ) : onBasis (pull w) = w :=
  funext (pull_step w)

theorem pull_onBasis (χ : G d → ℝ) (hc : RealCharacter _ χ) : pull (onBasis χ) = χ := by
  obtain ⟨w,⟨_,rfl⟩,_⟩ := (character_sphere χ).mp hc
  rw [onBasis_pull]

theorem onBasis_ne_zero (χ : G d → ℝ) (hc : RealCharacter _ χ) : onBasis χ ≠ 0 := by
  apply (pull_iff _).mp
  rwa [pull_onBasis χ hc]

theorem continuous_pull (d : ℕ) : Continuous (pull (d:=d)) := by
  apply continuous_pi
  intro g
  change Continuous (fun w : Fin d → ℝ => ∑ i, w i * ((project d g).toAdd i : ℝ))
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul_const _)

theorem continuous_onBasis (d : ℕ) : Continuous (onBasis (d:=d)) :=
  continuous_pi fun i => continuous_apply (embed d (Multiplicative.ofAdd (step (i,false))))

/-- The nonzero real covectors and the nonzero characters with their
topologies of pointwise convergence are homeomorphic. -/
def characterHomeomorph (d : ℕ) :
    {w : Fin d → ℝ // w ≠ 0} ≃ₜ {χ : G d → ℝ // RealCharacter _ χ} where
  toFun w := ⟨pull w.val,pull_real _ w.property⟩
  invFun χ := ⟨onBasis χ.val,onBasis_ne_zero _ χ.property⟩
  left_inv w := Subtype.ext (onBasis_pull w.val)
  right_inv χ := Subtype.ext (pull_onBasis _ χ.property)
  continuous_toFun := ((continuous_pull d).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_onBasis d).comp continuous_subtypeVal).subtype_mk _

theorem characterHomeomorph_apply (w : {w : Fin d → ℝ // w ≠ 0}) :
    (characterHomeomorph d w).val = pull w.val := rfl

theorem characterHomeomorph_symm_apply (χ : {χ : G d → ℝ // RealCharacter _ χ}) (i : Fin d) :
    ((characterHomeomorph d).symm χ).val i =
      χ.val (embed d (Multiplicative.ofAdd (step (i,false)))) := rfl

theorem pull_scale_iff (u v : Fin d → ℝ) (t : ℝ) :
    (∀ g, pull u g = t * pull v g) ↔ ∀ i, u i = t * v i := by
  constructor
  · intro h i
    simpa only [pull_step] using h (embed d (Multiplicative.ofAdd (step (i,false))))
  · intro h g
    simp only [pull,evalR,h,mul_sum,mul_assoc]

/-- Positive scalar equivalence, without identifying antipodal points. -/
def positiveRays {I : Type} (p : (I → ℝ) → Prop) : Setoid {x // p x} where
  r x y := ∃ t : ℝ, 0 < t ∧ ∀ i, x.val i = t * y.val i
  iseqv := by
    constructor
    · exact fun x => ⟨1,one_pos,fun i => (one_mul _).symm⟩
    · rintro x y ⟨t,ht,h⟩
      exact ⟨t⁻¹,inv_pos.mpr ht,fun i => by rw [h,inv_mul_cancel_left₀ ht.ne']⟩
    · rintro x y z ⟨t,ht,h⟩ ⟨u,hu,k⟩
      exact ⟨t*u,mul_pos ht hu,fun i => by rw [h,k,mul_assoc]⟩

abbrev covectorRays (d : ℕ) := positiveRays (fun w : Fin d → ℝ => w ≠ 0)
abbrev characterRays (d : ℕ) := positiveRays (RealCharacter (G d))

theorem characterHomeomorph_ray_iff (u v : {w : Fin d → ℝ // w ≠ 0}) :
    covectorRays d u v ↔ characterRays d (characterHomeomorph d u) (characterHomeomorph d v) := by
  exact exists_congr fun t => and_congr_right fun _ => (pull_scale_iff u.val v.val t).symm

/-- The induced homeomorphism on the two spaces of positive rays, equipped
with their quotient topologies. -/
def rayHomeomorph (d : ℕ) :
    Quotient (covectorRays d) ≃ₜ Quotient (characterRays d) where
  toEquiv := Quotient.congr (characterHomeomorph d).toEquiv characterHomeomorph_ray_iff
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp (characterHomeomorph d).continuous
  continuous_invFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp (characterHomeomorph d).symm.continuous

theorem rayHomeomorph_apply (w : {w : Fin d → ℝ // w ≠ 0}) :
    rayHomeomorph d (Quotient.mk _ w) = Quotient.mk _ (characterHomeomorph d w) := rfl

/-- The standard sphere for the max norm on real coordinate space. -/
abbrev unitSphere (d : ℕ) := Metric.sphere (0 : Fin d → ℝ) 1

theorem sphere_norm (w : unitSphere d) : ‖w.val‖ = 1 := by
  have h : dist w.val 0 = 1 := w.property
  rwa [dist_zero_right] at h

def sphereInclude (w : unitSphere d) : {v : Fin d → ℝ // v ≠ 0} :=
  ⟨w.val,norm_pos_iff.mp (by rw [sphere_norm]; exact one_pos)⟩

def unitDirection (w : {v : Fin d → ℝ // v ≠ 0}) : unitSphere d :=
  ⟨‖w.val‖⁻¹ • w.val,by
    change dist _ 0 = 1
    have hn := norm_pos_iff.mpr w.property
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,
      inv_mul_cancel₀ hn.ne']⟩

theorem unitDirection_eq (u v : {w : Fin d → ℝ // w ≠ 0})
    (h : covectorRays d u v) : unitDirection u = unitDirection v := by
  obtain ⟨t,ht,he⟩ := h
  have H : u.val = t • v.val := funext he
  apply Subtype.ext
  change ‖u.val‖⁻¹ • u.val = ‖v.val‖⁻¹ • v.val
  rw [H,norm_smul,Real.norm_of_nonneg ht.le,smul_smul,mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ ht.ne',mul_one]

theorem continuous_unitDirection (d : ℕ) : Continuous (unitDirection (d:=d)) := by
  have h : Continuous (fun w : {v : Fin d → ℝ // v ≠ 0} => w.val) := continuous_subtypeVal
  exact ((h.norm.inv₀ fun w => (norm_pos_iff.mpr w.property).ne').smul h).subtype_mk _

/-- Every positive real covector ray contains a unique unit vector, varying
continuously with the ray. -/
def covectorSphereHomeomorph (d : ℕ) : Quotient (covectorRays d) ≃ₜ unitSphere d where
  toFun := Quotient.lift unitDirection unitDirection_eq
  invFun w := Quotient.mk _ (sphereInclude w)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ w =>
      apply Quotient.sound
      exact ⟨‖w.val‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr w.property),fun i => rfl⟩
  right_inv w := by
    apply Subtype.ext
    change ‖w.val‖⁻¹ • w.val = w.val
    rw [sphere_norm,inv_one,one_smul]
  continuous_toFun := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_unitDirection d
  continuous_invFun := by
    have h : Continuous (fun w : unitSphere d => w.val) := continuous_subtypeVal
    exact continuous_quotient_mk'.comp (h.subtype_mk _)

/-- The character sphere as a topological space. -/
def characterSphereHomeomorph (d : ℕ) : Quotient (characterRays d) ≃ₜ unitSphere d :=
  (rayHomeomorph d).symm.trans (covectorSphereHomeomorph d)

/-- All additive real-valued characters, now including the zero character. -/
def realCharacterSpace (d : ℕ) : Submodule ℝ (G d → ℝ) where
  carrier := {χ | ∀ g k, χ (g*k) = χ g + χ k}
  zero_mem' := fun _ _ => (zero_add _).symm
  add_mem' {x y} hx hy := by
    intro g h
    simp only [Pi.add_apply,hx g h,hy g h]
    ring
  smul_mem' t x hx := by
    intro g h
    simp only [Pi.smul_apply,hx g h,smul_add]

/-- Coordinates defined by the split lattice quotient are linear. -/
def characterLinearEquiv (d : ℕ) : (Fin d → ℝ) ≃ₗ[ℝ] realCharacterSpace d where
  toFun w := ⟨pull w,by
    intro g k
    simp [pull,evalR,toAdd_mul,mul_add,sum_add_distrib]⟩
  invFun χ := onBasis χ.val
  left_inv w := onBasis_pull w
  right_inv χ := by
    apply Subtype.ext
    change pull (onBasis χ.val) = χ.val
    obtain ⟨w,hw,_⟩ := character_coordinates χ.val χ.property
    rw [hw,onBasis_pull]
  map_add' u v := by
    apply Subtype.ext
    change pull (u+v) = pull u + pull v
    funext g
    simp [pull,evalR,add_mul,sum_add_distrib]
  map_smul' t u := by
    apply Subtype.ext
    change pull (t • u) = t • pull u
    funext g
    exact (pull_scale_iff _ _ _).mpr (fun _ => rfl) g

theorem realCharacterSpace_finrank (d : ℕ) :
    Module.finrank ℝ (realCharacterSpace d) = d := by
  rw [← (characterLinearEquiv d).finrank_eq,Module.finrank_pi,Fintype.card_fin]

/-- Nonzero rational points are dense on the real line. -/
private theorem dense_nonzero_rat :
    Dense (Set.range (fun q : ℚ => (q:ℝ)) ∩ ({0}ᶜ : Set ℝ)) := by
  have h : Dense (Set.range (fun q : ℚ => (q:ℝ))) := Rat.denseRange_cast
  exact h.inter_of_isOpen_right (dense_compl_singleton _) isOpen_compl_singleton

/-- A nonzero vector with rational coordinates belongs to a primitive
integral ray. Clear the coordinate denominators, then normalize. -/
theorem rational_ray_of_coordinates (w : Fin d → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, ∃ q : ℚ, (q:ℝ) = w i) : ∃ v : Vec d, Primitive v ∧ OnRay w v := by
  choose q eq using hq
  let b (i : Fin d) : ℤ := (q i).den
  let M : ℤ := ∏ i, b i
  let v : Vec d := fun i => (q i).num * ∏ j ∈ univ.erase i, b j
  have hm : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Int.ofNat_ne_zero.mpr (q i).den_ne_zero
  have he (i : Fin d) : w i * (M:ℝ) = (v i:ℝ) := by
    have hb : (b i:ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.ofNat_ne_zero.mpr (q i).den_ne_zero)
    have hi : w i * (b i:ℝ) = ((q i).num:ℝ) := by
      rw [←eq,Rat.cast_def]
      simp only [b, Int.cast_natCast] at hb ⊢
      exact div_mul_cancel₀ _ hb
    dsimp only [M,v]
    rw [←mul_prod_erase univ b (mem_univ i),Int.cast_mul,← mul_assoc,hi,Int.cast_mul]
  have hv : v ≠ 0 := by
    intro h
    apply hw
    funext i
    have hi := he i
    rw [h] at hi
    exact (mul_eq_zero.mp (show w i * (M:ℝ) = 0 by simpa using hi)).resolve_right
      (Int.cast_ne_zero.mpr hm)
  have hl : OnLine w v := by
    refine ⟨(M:ℝ)⁻¹,fun i => ?_⟩
    rw [←he,mul_comm (w i),inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr hm)]
  by_contra h
  exact (primitive_rays w hw (weight v)).mpr
    (fun u hu _ hru => h ⟨u,hu,hru⟩) v hv le_rfl hl

/-- Rational directions are dense in every positive dimension. -/
theorem rational_dense (hd : 0 < d) :
    Dense {w : Fin d → ℝ | ∃ v : Vec d, Primitive v ∧ OnRay w v} := by
  let q : Set ℝ := Set.range (fun r : ℚ => (r:ℝ)) ∩ {0}ᶜ
  have h : Dense (Set.univ.pi (fun _ : Fin d => q)) :=
    dense_pi _ (fun _ _ => dense_nonzero_rat)
  apply h.mono
  intro w hw
  have hh := Set.mem_univ_pi.mp hw
  refine rational_ray_of_coordinates w ?_ (fun i => (hh i).1)
  exact fun he => (hh ⟨0,hd⟩).2 (congrFun he _)

/-- In dimension at least two the irrational directions are also dense.
Independently approximate coordinate zero by an irrational and the remaining
coordinates by nonzero rationals. The first two coordinates then cannot
have rational ratio. -/
theorem irrational_dense (hd : 2 ≤ d) :
    Dense {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hba : b ≠ a := by simp [a,b]
  let cells (i : Fin d) : Set ℝ := if i = a then {x : ℝ | Irrational x}
    else Set.range (fun r : ℚ => (r:ℝ)) ∩ {0}ᶜ
  have h : Dense (Set.univ.pi cells) := by
    apply dense_pi
    intro i _
    unfold cells
    split
    · exact dense_irrational
    · exact dense_nonzero_rat
  apply h.mono
  intro w hw
  have hh := Set.mem_univ_pi.mp hw
  have ha : Irrational (w a) := by simpa [cells] using hh a
  have hb : w b ∈ Set.range (fun r : ℚ => (r:ℝ)) ∩ ({0}ᶜ : Set ℝ) := by
    simpa [cells,hba] using hh b
  obtain ⟨q,hq⟩ := hb.1
  change (q:ℝ) = w b at hq
  have hbn : w b ≠ 0 := hb.2
  refine ⟨fun he => ha.ne_zero (congrFun he a),?_⟩
  rintro v _ ⟨t,_,ht⟩
  have hn : (v b:ℝ) ≠ 0 := by
    intro hzero
    exact hbn ((ht b).trans (by rw [hzero,mul_zero]))
  apply ha.ne_rat (q * (v a:ℚ) / (v b:ℚ))
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_intCast,Rat.cast_intCast,hq,
    ht a,ht b,eq_div_iff hn]
  ring

/-- The complement of a nonzero integral line is open. A nonzero coordinate
of the direction determines the only possible scalar. -/
private theorem open_off_line {v : Vec d} (hv : v ≠ 0) :
    IsOpen {w : Fin d → ℝ | ¬ OnLine w v} := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : (v j:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  have he : {w : Fin d → ℝ | ¬ OnLine w v} =
      ⋃ i, {w : Fin d → ℝ | w i ≠ w j / (v j:ℝ) * (v i:ℝ)} := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro hn
      by_contra! h
      exact hn ⟨_,h⟩
    · rintro ⟨i,hi⟩ ⟨t,ht⟩
      apply hi
      rw [ht i,ht j,mul_div_cancel_right₀ _ hj']
  rw [he]
  apply isOpen_iUnion
  intro i
  exact isOpen_ne_fun (continuous_apply i)
    (((continuous_apply (A:=fun _ : Fin d => ℝ) j).div_const (v j:ℝ)).mul_const (v i:ℝ))

/-- In all dimensions the irrational directions form a countable intersection
of open sets. -/
theorem irrational_gdelta (d : ℕ) :
    IsGδ {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by
  have he : {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} =
      ({0}ᶜ : Set (Fin d → ℝ)) ∩
        ⋂ v : {v : Vec d // v ≠ 0}, {w : Fin d → ℝ | ¬ OnLine w v.val} := by
    ext w
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hw,h⟩
      refine ⟨hw,fun v => ?_⟩
      exact (primitive_rays w hw (weight v.val)).mpr (fun u hu _ => h u hu)
        v.val v.property le_rfl
    · rintro ⟨hw,h⟩
      refine ⟨hw,fun v hv => ?_⟩
      exact (primitive_rays w hw (weight v)).mp (fun u hu _ => h ⟨u,hu⟩) v hv le_rfl
  rw [he]
  exact isOpen_compl_singleton.isGδ.inter
    (IsGδ.iInter (fun v => (open_off_line v.property).isGδ))

theorem irrational_interior_empty (hd : 0 < d) :
    interior {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} = ∅ := by
  apply Set.eq_empty_of_subset_empty
  rw [← (rational_dense hd).interior_compl]
  apply interior_mono
  rintro w ⟨_,h⟩ ⟨v,hv,hr⟩
  exact h v hv hr

theorem irrational_not_open (hd : 2 ≤ d) :
    ¬ IsOpen {w : Fin d → ℝ | w ≠ 0 ∧ ∀ v : Vec d, Primitive v → ¬ OnRay w v} := by
  intro ho
  exact (irrational_dense hd).nonempty.ne_empty
    (ho.interior_eq.symm.trans (irrational_interior_empty (by omega)))

open Resolution

/-- The real character and the integral character associated to a lattice quotient. -/
def realAt {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (w : Fin d → ℝ) (g : J) :=
  evalR w (p g).toAdd

def intAt {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (v : Vec d) :
    J →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (pair v (p g).toAdd)
  map_one' := by rw [map_one]; exact congrArg Multiplicative.ofAdd (pair_zero v)
  map_mul' g h := by
    rw [map_mul, toAdd_mul]
    apply congrArg Multiplicative.ofAdd
    exact (Finset.sum_congr rfl fun i _ => mul_add (v i) ((p g).toAdd i) ((p h).toAdd i)).trans
      Finset.sum_add_distrib

/-- Give the canonical submonoid instance a common name across module boundaries. -/
theorem subgroupMonoidClass (J : Type) [Group J] : SubmonoidClass (Subgroup J) J :=
  inferInstance

attribute [local instance 1200] subgroupMonoidClass

/-- All conclusions here are independent of the geometric inputs. -/
def VerifiedPart {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) : Prop :=
  Group.FG J ∧ (∀ g : J, ∀ k : ℕ, 0 < k → g^k = 1 → g = 1) ∧
  (∃ e : Multiplicative (Vec d) →* J, ∀ z, p (e z) = z) ∧
  (∃ e : MulAut J, Involutive e ∧ ∀ g, p (e g) = (p g)⁻¹) ∧
  (∀ χ : J → ℝ, (∀ g h, χ (g*h) = χ g + χ h) → ∃! f : Vec d →+ ℝ, ∀ g, χ g = f (p g).toAdd) ∧
  (∀ χ : J → ℝ, RealCharacter J χ ↔ ∃! w : Fin d → ℝ, w ≠ 0 ∧ χ = realAt p w) ∧
  (∃ e : {w : Fin d → ℝ // w ≠ 0} ≃ₜ {χ : J → ℝ // RealCharacter J χ},
    ∀ w, (e w).val = realAt p w.val) ∧
  Nonempty (Quotient (positiveRays (RealCharacter J)) ≃ₜ Metric.sphere (0 : Fin d → ℝ) 1) ∧
  (∀ v : Vec d, Primitive v → Surjective (intAt p v) ∧ (Group.FG (intAt p v).ker ↔ 1 < weight v)) ∧
  ∀ (R : Type) [CommRing R] [Nontrivial R],
    (∀ D₀ : AddSubgroup (Vec d), ∀ m, TypeFP (D₀.toSubgroup.comap p) R m → Avoids D₀ m) ∧
    (∀ v : Vec d, Primitive v → ¬ TypeFP (intAt p v).ker R (weight v)) ∧
    (∀ w : Fin d → ℝ, w ≠ 0 → (HomSigma J R (realAt p w) 1 ↔
      ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v)) ∧
    ∀ w : Fin d → ℝ, ∀ m, HomSigma J R (realAt p w) m →
      ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v

theorem properties (hd : 0 < d) : VerifiedPart (project d) :=
  ⟨G_fg hd,G_torsion_free,⟨embed d,split_project⟩,antipodal d,full_character,
    character_sphere,⟨characterHomeomorph d,fun _ => rfl⟩,⟨characterSphereHomeomorph d⟩,
    fun v hv => ⟨integral_onto v hv,integral_fg hd v hv⟩,
    fun R _ _ => ⟨fun D₀ m hf => Classical.byContradiction (fun hn => overG_not_fp D₀ m hn R hf),
      integral_not_fp R,sigma_one hd R,pull_necessary R⟩⟩

theorem verified_extension (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p :=
  ⟨G d,inferInstance,project d,properties hd⟩

/-- The two comparisons between geometric and module-theoretic finiteness. -/
def ComparisonInput : Prop :=
  ∀ (J : Type) [Group J] (m : ℕ) (R : Type) [CommRing R] [Nontrivial R],
    (TypeF J m → TypeFP J R m) ∧ (AllF J → ∀ χ, InSigma J χ m → HomSigma J R χ m)

/-- The stated formulas for all coefficient rings and all degrees. -/
def AllDegrees {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) : Prop :=
  AllF J ∧ (∀ v : Vec d, Primitive v → ∀ m, TypeF (intAt p v).ker m ↔ m < weight v) ∧
  ∀ (R : Type) [CommRing R] [Nontrivial R] (m : ℕ),
    (∀ D₀ : AddSubgroup (Vec d), (TypeF (D₀.toSubgroup.comap p) m ↔ Avoids D₀ m) ∧
      (TypeFP (D₀.toSubgroup.comap p) R m ↔ Avoids D₀ m)) ∧
    ∀ w : Fin d → ℝ, w ≠ 0 → (InSigma J (realAt p w) m ↔ HomSigma J R (realAt p w) m) ∧
      (HomSigma J R (realAt p w) m ↔ ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v)

theorem all_degrees_formula (hd : 0 < d) (hb : BrownInput) (ht : AllF T)
    (km : GraphWreathInput) (ca : CentralActionInput) (fi : FIndexInput)
    (si : SigmaIndexInput) (cp : ComparisonInput) : AllDegrees (project d) := by
  have hm := fun s => mark_all s circle_oligo (circleKeep_all hb ht km) km
  have hf : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix (circleGraph d) ⊤ a) :=
    fun _ a => circle_stabilizers km hm a
  have hall := G_all hd km fi hf
  refine ⟨hall,?_,fun R _ _ m => ⟨?_,?_⟩⟩
  · intro v hv m
    refine ⟨fun h => ?_,integral_typeF hd km fi v hv
      (fun _ a => circle_stabilizers_over km hm _ a) m⟩
    exact lt_of_not_ge fun he => integral_not_fp ℤ v hv
      (typeFP_of_le he ((cp (integral v).ker m ℤ).1 h))
  · intro D₀
    have hp := circle_typeF hd km fi D₀ (fun _ a => circle_stabilizers_over km hm _ a) m
    have hfp := (cp (overG D₀) m R).1
    have hn : TypeFP (overG D₀) R m → Avoids D₀ m :=
      fun h => Classical.byContradiction fun ha => overG_not_fp D₀ m ha R h
    exact ⟨⟨hn ∘ hfp,hp⟩,⟨hn,hfp ∘ hp⟩⟩
  · intro w hw
    have hp := sigma_positive hd km ca si hf hall w hw m
    have hfp := (cp (G d) m R).2 hall (pull w)
    have hn := pull_necessary R w m
    exact ⟨⟨hfp,hp ∘ hn⟩,⟨hn,hfp ∘ hp⟩⟩

theorem extension_formula (hd : 0 < d) (hb : BrownInput) (ht : AllF T)
    (km : GraphWreathInput) (ca : CentralActionInput) (fi : FIndexInput)
    (si : SigmaIndexInput) (cp : ComparisonInput) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧ AllDegrees p :=
  ⟨G d,inferInstance,project d,properties hd,all_degrees_formula hd hb ht km ca fi si cp⟩

theorem same_group (form : AllDegrees (project 2)) : ThreeProperties (G 2) := by
  let : Infinite Points := infinite_points
  have chart (x : ℝ) (m : ℕ) :
      InSigma (G 2) (pull (fun i : Fin 2 => if i = 0 then x else 1)) m ↔ x ∈ Chart action m := by
    obtain ⟨h,h'⟩ := (form.2.2 ℤ m).2 _ (slope_nonzero x)
    exact (h.trans h').trans (stabilizer_rays action (by decide : 0 < 2) _ (slope_nonzero x) m).symm
  refine ⟨form.1,fun m => ?_,?_,?_⟩
  · by_contra h
    apply (chart_strict action m).2
    intro x hx
    apply (chart x (m+1)).mp
    by_contra h'
    exact h ⟨_,(chart x m).mpr hx,h'⟩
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
    have he : (⋂ m : ℕ, Chart action m) = line ⁻¹' s := by
      ext x
      rw [Set.mem_iInter,Set.mem_preimage,hspec _ (pull_real _ (slope_nonzero x))]
      exact (forall_congr' (chart x)).symm
    apply (chart_limit action).2.2.2
    rw [he]
    exact hs.preimage hline
  · obtain ⟨K,hi,hk⟩ := covers
    refine ⟨K,hi,fun n => ?_⟩
    obtain ⟨hK,hne,f,hf,⟨e⟩,_⟩ := hk n
    have hv : Primitive (slope n) := ⟨step (1,false),by simp [pair,step,slope]⟩
    have hw : weight (slope n) = n+1 := by simp [weight,Fin.sum_univ_two,slope]
    refine ⟨hK,hne,f,hf,typeF_equiv e.symm ((form.2.1 _ hv _).mpr (by omega)),fun h => ?_⟩
    have := (form.2.1 _ hv _).mp (typeF_equiv e h)
    omega

theorem full_reduction (hb : BrownInput) (ht : AllF T) (km : GraphWreathInput)
    (ca : CentralActionInput) (fi : FIndexInput) (si : SigmaIndexInput) (cp : ComparisonInput) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)),
      VerifiedPart p ∧ AllDegrees p ∧ ThreeProperties J := by
  have h := all_degrees_formula (by decide : 0 < 2) hb ht km ca fi si cp
  exact ⟨G 2,inferInstance,project 2,properties (by decide),h,same_group h⟩

open Resolution in
/-- The first two homological Sigma inclusions are strict on the full
character space of the same rank-two group, over every nonzero ring. -/
theorem first_drops (R : Type) [CommRing R] [Nontrivial R] (m : ℕ) (hm : m ≤ 1) :
    {χ | HomSigma (G 2) R χ (m+1)} ⊂ {χ | HomSigma (G 2) R χ m} := by
  refine ⟨?_,?_⟩
  · rintro χ ⟨hc,hf⟩
    exact ⟨hc,typeFP_of_le (Nat.le_succ m) hf⟩
  intro h
  let w := fun i : Fin 2 => if i = 0 then (m:ℝ) else 1
  have hw : w ≠ 0 := by
    intro hz
    have := congrFun hz 1
    simp [w] at this
  have hs : HomSigma (G 2) R (pull w) m := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl|rfl
    · exact ⟨pull_real _ hw,fp_zero _ _⟩
    · apply (sigma_one (by decide) R w hw).mpr
      apply (dyadic_sigma_one (by decide) R w hw).mp
      simpa [w,sigmaPath] using (sharp_second_degree R).2.2.2.1
  have hv : Primitive (slope m) := ⟨step (1,false),by simp [pair,step,slope]⟩
  have hv' : weight (slope m) = m+1 := by simp [weight,Fin.sum_univ_two,slope]
  apply pull_necessary R w (m+1) (h hs) (slope m) hv hv'.le
  exact ⟨1,one_pos,fun i => by simp [w,slope]⟩

open Resolution

/-- The abelian rank is witnessed by the dimension of the real character space. -/
theorem betti_realization (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)) (A : Submodule ℝ (J → ℝ)),
      VerifiedPart p ∧ (∀ χ, χ ∈ A ↔ ∀ g h, χ (g*h) = χ g + χ h) ∧ Module.finrank ℝ A = d :=
  ⟨G d,inferInstance,project d,realCharacterSpace d,properties hd,fun _ => Iff.rfl,
    realCharacterSpace_finrank d⟩

/-- All rational rays are absent from the intersection. Hence even without
the positive inclusion the intersection has empty interior in coordinates. -/
theorem intersection_thin (hd : 0 < d) :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)), VerifiedPart p ∧
      ∀ (R : Type) [CommRing R] [Nontrivial R],
        interior {w : Fin d → ℝ | ∀ m, HomSigma J R (realAt p w) m} = ∅ := by
  refine ⟨G d,inferInstance,project d,properties hd,fun R _ _ => ?_⟩
  apply Set.eq_empty_of_subset_empty
  rw [← irrational_interior_empty hd]
  apply interior_mono
  intro w hw
  refine ⟨(pull_iff w).mp (hw 0).choose,fun v hv => ?_⟩
  exact pull_necessary R w _ (hw (weight v)) v hv le_rfl

theorem verified_rank_two :
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)), VerifiedPart p ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] (m : ℕ), m ≤ 1 →
        {χ | HomSigma J R χ (m+1)} ⊂ {χ | HomSigma J R χ m}) ∧
      ∃ K : ℕ → Subgroup J, Injective K ∧
        ∀ n, (K n).index = n+2 ∧ K n ≠ ⊤ ∧ ∃ f : K n →* Multiplicative ℤ,
          Surjective f ∧ Nonempty (f.ker ≃* (intAt p (slope n)).ker) ∧
          (Group.FG f.ker ↔ 0 < n) ∧ ∀ (R : Type) [CommRing R] [Nontrivial R],
            ¬ TypeFP f.ker R (n+1) :=
  ⟨G 2,inferInstance,project 2,properties (by decide),first_drops,covers⟩

abbrev RaySpace (J : Type) [Group J] := Quotient (positiveRays (RealCharacter J))
def missed (J : Type) [Group J] : Set (RaySpace J) :=
  {r | ∃ χ : {x : J → ℝ // RealCharacter J x},
    Quotient.mk (positiveRays (RealCharacter J)) χ = r ∧ ¬ ∀ m, InSigma J χ.val m}

/-- The exceptional set in the quotient is a countable union of singletons
or empty sets, one for each integral covector. -/
theorem countable_missed {J : Type} [Group J] (p : J →* Multiplicative (Vec d))
    (hv : VerifiedPart p) (hf : AllDegrees p) : (missed J).Countable := by
  let bad (v : Vec d) : Set (RaySpace J) :=
    {r | ∃ χ : {x : J → ℝ // RealCharacter J x},
      Quotient.mk (positiveRays (RealCharacter J)) χ = r ∧
        ∃ t : ℝ, 0 < t ∧ ∀ g, χ.val g = t * (pair v (p g).toAdd : ℝ)}
  have hsmall (v : Vec d) : (bad v).Subsingleton := by
    rintro x ⟨χ,rfl,t,ht,he⟩ y ⟨ψ,rfl,u,hu,hu'⟩
    apply Quotient.sound
    refine ⟨t/u,div_pos ht hu,fun g => ?_⟩
    rw [he,hu',← mul_assoc,div_mul_cancel₀ _ hu.ne']
  refine (Set.countable_iUnion fun v => (hsmall v).countable).mono ?_
  rintro r ⟨χ,rfl,hχ⟩
  obtain ⟨m,hm⟩ := not_forall.mp hχ
  obtain ⟨w,⟨hw,he⟩,_⟩ := (hv.2.2.2.2.2.1 χ.val).mp χ.property
  rw [he] at hm
  obtain ⟨h₁,h₂⟩ := (hf.2.2 ℤ m).2 w hw
  have hn := mt (h₁.trans h₂).mpr hm
  push Not at hn
  obtain ⟨v,_,_,t,ht,hwv⟩ := hn
  apply Set.mem_iUnion.mpr
  refine ⟨v,χ,rfl,t,ht,fun g => ?_⟩
  rw [he]
  simp only [realAt,evalR,pair,Int.cast_sum,Int.cast_mul,mul_sum,hwv,mul_assoc]

open MeasureTheory in
theorem limit_measure {J : Type} [Group J] (p : J →* Multiplicative (Vec d))
    (hv : VerifiedPart p) (hf : AllDegrees p) [MeasurableSpace (RaySpace J)]
    (μ : Measure (RaySpace J)) [NullSingletonClass μ] : μ (missed J) = 0 :=
  (countable_missed p hv hf).measure_zero μ

/-- On the quotient by positive scaling, both the excluded rays and
the rays surviving in every degree are dense. -/
theorem ray_density {J : Type} [Group J] (p : J →* Multiplicative (Vec d))
    (hd : 2 ≤ d) (hv : VerifiedPart p) (hf : AllDegrees p) :
    Dense (missed J) ∧ Dense (missed J)ᶜ := by
  obtain ⟨e,he⟩ := hv.2.2.2.2.2.2.1
  let π : {w : Fin d → ℝ // w ≠ 0} → RaySpace J :=
    fun w => Quotient.mk (positiveRays (RealCharacter J)) (e w)
  have hπ : Continuous π := continuous_quotient_mk'.comp e.continuous
  have hs : Surjective π := Quotient.mk_surjective.comp e.surjective
  have ho : IsOpenMap (fun w : {w : Fin d → ℝ // w ≠ 0} => w.val) :=
    (isOpen_compl_singleton (x := (0 : Fin d → ℝ))).isOpenMap_subtypeVal
  constructor
  · have hr := (rational_dense (show 0 < d by omega)).preimage ho
    apply (hs.denseRange.dense_image hπ hr).mono
    rintro _ ⟨w,⟨v,hv',hray⟩,rfl⟩
    refine ⟨e w,rfl,fun hall => ?_⟩
    have hm := hall (weight v)
    rw [he] at hm
    obtain ⟨h₁,h₂⟩ := (hf.2.2 ℤ (weight v)).2 w.val w.property
    exact (h₁.trans h₂).mp hm v hv' le_rfl hray
  · have hi := (irrational_dense hd).preimage ho
    apply (hs.denseRange.dense_image hπ hi).mono
    rintro _ ⟨w,⟨_,hirr⟩,rfl⟩ ⟨χ,hχ,hn⟩
    obtain ⟨t,ht,hscale⟩ := Quotient.exact hχ
    apply hn
    intro m
    rw [show χ.val = fun g => t * (e w).val g from funext hscale,
      sigma_scale _ ht,he]
    obtain ⟨h₁,h₂⟩ := (hf.2.2 ℤ m).2 w.val w.property
    exact (h₁.trans h₂).mpr (fun v hv' _ => hirr v hv')

open Resolution

theorem all_strict {J : Type} [Group J] (p : J →* Multiplicative (Vec d)) (hd : 2 ≤ d)
    (hv : VerifiedPart p) (hf : AllDegrees p) (R : Type) [CommRing R] [Nontrivial R] (m : ℕ) :
    {χ | InSigma J χ (m+1)} ⊂ {χ | InSigma J χ m} ∧
    {χ | HomSigma J R χ (m+1)} ⊂ {χ | HomSigma J R χ m} := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hi : i ≠ j := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  let v : Vec d := fun k => if i = k then m else if j = k then 1 else 0
  let w : Fin d → ℝ := fun k => (v k:ℝ)
  have hw : w ≠ 0 := by intro h; have := congrFun h j; simp [w,v,hi] at this
  have hpr : Primitive v := ⟨step (j,false),by simp [pair,step,v,hi,mul_ite]⟩
  have hwt : weight v = m+1 := by
    have h (k : Fin d) : (v k).natAbs =
        (if i = k then m else 0) + (if j = k then 1 else 0) := by
      by_cases h : i = k
      · subst k
        simp [v,hi.symm]
      · simp [v,h,apply_ite Int.natAbs]
    simp [weight,h,sum_add_distrib]
  have hn : ¬ HomSigma J R (realAt p w) (m+1) := by
    intro h
    exact ((hf.2.2 R _).2 _ hw).2.mp h v hpr hwt.le ⟨1,one_pos,fun _ => (one_mul _).symm⟩
  have hp : HomSigma J R (realAt p w) m := by
    apply ((hf.2.2 R _).2 _ hw).2.mpr
    rintro u hu hle ⟨t,ht,he⟩
    have hne : u ≠ 0 := by rintro rfl; obtain ⟨z,hz⟩ := hu; simp [pair] at hz
    have ho := full_order_oligo (X:=ℚ)
    have ha := (orbit_threshold ho (perp v) m).mp
      ((primitive_threshold ho hpr m).mpr (by omega))
    obtain ⟨z,hz,hnz⟩ := ha u hne hle
    change pair v z = 0 at hz
    have heq : (pair v z:ℝ) = t * (pair u z:ℝ) := by
      rw [show (pair v z:ℝ) = evalR w z by simp [pair,evalR,w]]
      simp only [evalR,pair,Int.cast_sum,Int.cast_mul,mul_sum,he,mul_assoc]
    rw [hz,Int.cast_zero] at heq
    exact hnz (Int.cast_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left ht.ne'))
  have compare (χ : J → ℝ) (hc : RealCharacter J χ) (n : ℕ) :
      InSigma J χ n ↔ HomSigma J R χ n := by
    obtain ⟨u,⟨hu,rfl⟩,_⟩ := (hv.2.2.2.2.2.1 χ).mp hc
    exact ((hf.2.2 R n).2 _ hu).1
  have hle : {χ | HomSigma J R χ (m+1)} ⊆ {χ | HomSigma J R χ m} := by
    rintro χ ⟨hc,h⟩
    exact ⟨hc,typeFP_of_le (Nat.le_succ _) h⟩
  refine ⟨⟨?_,?_⟩,hle,fun h => hn (h hp)⟩
  · intro χ h
    exact (compare χ h.1 _).mpr (hle ((compare χ h.1 _).mp h))
  · intro h
    exact hn ((compare _ hp.choose _).mp (h ((compare _ hp.choose _).mpr hp)))

end Circle
end
end
end Schesler
