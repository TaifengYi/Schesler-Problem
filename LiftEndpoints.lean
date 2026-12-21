/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

import all SolutionCore
public import SolutionCore
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Translation identities from the lifted endpoint table

The three rows in Section 9 use eighths as the unit of length. Recording
the images on the line keeps track of the number of full turns.
-/

namespace Schesler.Circle.Endpoints
open DyadicAction

noncomputable section

/-- The affine interpolation on a single interval, with both pairs of
endpoints measured in eighths. -/
def MapsPiece (g : T) (a b c d : ℚ) : Prop :=
  ∀ (x : D) (t : ℚ), 0 ≤ t → t ≤ 1 → 8 * (x : ℚ) = a + (b-a)*t →
    8 * (g.val x : ℚ) = c + (d-c)*t

private theorem next_turn {g : T} {a b c d : ℚ} (hs : MapsPiece g a b c d) :
    MapsPiece g (a+8) (b+8) (c+8) (d+8) := by
  intro x t ht ht' hx
  have e : ((x-1 : D) : ℚ) = (x : ℚ) - 1 := by simp
  have h := hs (x-1) t ht ht' (by rw [e]; linarith)
  have hper : g.val x = g.val (x-1) + 1 := by
    simpa only [sub_add_cancel] using g.property.1 (x-1)
  rw [hper, Subring.coe_add,Subring.coe_one]
  linarith

/-- Every point of the closed period has an interval and an affine parameter.
The proof works also for the rightmost endpoint. -/
private theorem locate (p : ℕ → ℚ) (k : ℕ) (hk : 0 < k)
    (hinc : ∀ i < k, p i < p (i+1)) {q : ℚ} (h0 : p 0 ≤ q) (h1 : q ≤ p k) :
    ∃ i < k, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ q = p i + (p (i+1) - p i)*t := by
  have bracket : ∃ i < k, p i ≤ q ∧ q ≤ p (i+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases le_total (p k) q with h|h
      · exact ⟨k, Nat.lt_succ_self _, h, h1⟩
      by_cases hz : k = 0
      · subst k
        exact ⟨0, by decide, h0, h1⟩
      exact (ih (by omega) (fun i hi => hinc _ (by omega)) h).imp
        (fun _ e => ⟨Nat.lt_succ_of_lt e.1,e.2⟩)
  obtain ⟨i, hi, hl, hr⟩ := bracket
  have hp := sub_pos.mpr (hinc i hi)
  refine ⟨i, hi, (q - p i)/(p (i+1) - p i), div_nonneg (sub_nonneg.mpr hl) hp.le,
    (div_le_one hp).mpr (by linarith), ?_⟩
  rw [mul_div_cancel₀ _ hp.ne']
  ring

/-- A finite row suffices. If the lift advances the subdivision by $u$
places and $nu=2k$, the $n$-th power is translation by two. -/
theorem two_turns (g : T) (p : ℕ → ℚ) (k u n : ℕ)
    (hk : 0 < k) (hcount : n*u = 2*k) (hz : p 0 = 0)
    (hperiod : ∀ i, p (i+k) = p i + 8)
    (hinc : ∀ i < k, p i < p (i+1))
    (htab : ∀ i < k, MapsPiece g (p i) (p (i+1)) (p (i+u)) (p (i+u+1))) :
    g ^ n = translate (1+1) := by
  have step (i : ℕ) : MapsPiece g (p i) (p (i+1)) (p (i+u)) (p (i+u+1)) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < k
      · exact htab i hi
      have h := next_turn (ih (i-k) (by omega))
      rw [show i = i-k+k by omega, show i-k+k+1 = i-k+1+k by omega,
        show i-k+k+u = i-k+u+k by omega, show i-k+u+k+1 = i-k+u+1+k by omega,
        hperiod, hperiod, hperiod, hperiod]
      exact h
  apply t_ext
  intro x hx hx'
  change (0:ℚ) ≤ x at hx
  change (x:ℚ) ≤ 1 at hx'
  have hend : p k = 8 := by simpa [hz] using hperiod 0
  obtain ⟨i, _, t, ht, ht', he⟩ := locate p k hk hinc (q := 8*(x:ℚ))
    (by rw [hz]; linarith) (by rw [hend]; linarith)
  have iter (j : ℕ) :
      8 * ((g^j).val x : ℚ) = p (i+j*u) + (p (i+j*u+1) - p (i+j*u))*t := by
    induction j with
    | zero =>
      rw [pow_zero, zero_mul, add_zero]
      exact he
    | succ j ih =>
      rw [pow_succ', Nat.succ_mul, ← add_assoc]
      exact step (i+j*u) ((g^j).val x) t ht ht' ih
  have ret := iter n
  rw [hcount, two_mul, ← add_assoc, show i+k+k+1 = i+1+k+k by omega,
    hperiod, hperiod, hperiod, hperiod] at ret
  apply Subtype.ext
  change ((g^n).val x : ℚ) = (x : ℚ) + (1+1)
  linarith


/-- Turn an affine piece of a unit-interval map into a lifted piece of its
translated periodic extension. The output endpoints retain their full turns. -/
private theorem row {f : F} {a b c d : ℚ} (hs : Span f a b c d) {s : D}
    {A B C E : ℚ} (hl : 0 ≤ a) (hr : b ≤ 1) (hab : a ≤ b)
    (ha : A = 8*a) (hb : B = 8*b) (hc : C = 8*(c+(s:ℚ))) (hd : E = 8*(d+(s:ℚ))) :
    MapsPiece (translate s * periodize f) A B C E := by
  intro x t ht ht' he
  rw [ha,hb] at he
  have hx : (x:ℚ) = a + (b-a)*t := by linarith
  have h0 : 0 ≤ (x:ℚ) := by linarith [mul_nonneg (sub_nonneg.mpr hab) ht]
  have h1 : (x:ℚ) ≤ 1 := by linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht')]
  change 8 * (((periodize f).val x + s : D):ℚ) = _
  rw [periodize_apply _ _ h0 h1,Subring.coe_add,hs x t ht ht' hx,hc,hd]
  ring

private theorem lower_half {f : F} {a b c d : ℚ} (hs : Span f a b c d) :
    Span f a ((a+b)/2) c ((c+d)/2) := by
  intro x t ht ht' hx
  rw [hs x (t/2) (by linarith) (by linarith) (by rw [hx];ring)]
  ring

private theorem upper_half {f : F} {a b c d : ℚ} (hs : Span f a b c d) :
    Span f ((a+b)/2) b ((c+d)/2) d := by
  intro x t ht ht' hx
  rw [hs x ((1+t)/2) (by linarith) (by linarith) (by rw [hx];ring)]
  ring

private theorem fixed_left (f : F) {a b : ℚ} (hab : a ≤ b) (hb : b ≤ 1/2) :
    Span (liftRight f) a b a b := by
  intro x t _ ht' hx
  rw [lift_left f x (by linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht')])]
  exact hx

/-- The three lifted subdivisions, in eighths. -/
def first : ℕ → ℚ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | i+3 => first i + 8

def second : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | i+5 => second i + 8

def third : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | i+6 => third i + 8

def shiftHalf : D := powTwo (-1)
def shiftQuarter : D := powTwo (-2)
def shiftFiveEighths : D := powTwo (-1) + powTwo (-3)

theorem half_shift : (shiftHalf:ℚ) = 1/2 := by
  change (2:ℚ)^(-1:ℤ) = 1/2
  norm_num

theorem quarter_shift : (shiftQuarter:ℚ) = 1/4 := by
  change (2:ℚ)^(-2:ℤ) = 1/4
  norm_num

theorem right_shift : (shiftFiveEighths:ℚ) = 5/8 := by
  change (2:ℚ)^(-1:ℤ) + (2:ℚ)^(-3:ℤ) = 5/8
  norm_num

/-- The first row maps 0,2,4 to 4,8,10. -/
theorem half_cube {f : F} (hf : Rot f) :
    (translate shiftHalf * periodize f)^3 = translate (1+1) := by
  apply two_turns _ first 3 2 3 (by decide) (by decide) rfl (fun _ => rfl)
  · intro i hi
    interval_cases i <;> norm_num [first]
  intro i hi
  interval_cases i
  · apply row hf.1 <;> norm_num [first,half_shift]
  · apply row hf.2.1 <;> norm_num [first,half_shift]
  · apply row hf.2.2 <;> norm_num [first,half_shift]


/-- The second row maps 0,1,2,4,6 to 2,4,6,8,9. -/
theorem quarter_fifth {f : F} (hf : Rot f) :
    (translate shiftQuarter * periodize f)^5 = translate (1+1) := by
  apply two_turns _ second 5 2 5 (by decide) (by decide) rfl (fun _ => rfl)
  · intro i hi
    interval_cases i <;> norm_num [second]
  intro i hi
  interval_cases i
  · apply row (lower_half hf.1) <;> norm_num [second,quarter_shift]
  · apply row (upper_half hf.1) <;> norm_num [second,quarter_shift]
  · apply row hf.2.1 <;> norm_num [second,quarter_shift]
  · apply row (lower_half hf.2.2) <;> norm_num [second,quarter_shift]
  · apply row (upper_half hf.2.2) <;> norm_num [second,quarter_shift]

/-- The last row maps 0,1,3,4,5,6 to 5,6,8,9,11,12. -/
theorem right_cube {f : F} (hf : Rot f) :
    (translate shiftFiveEighths * periodize (liftRight f))^3 = translate (1+1) := by
  apply two_turns _ third 6 4 3 (by decide) (by decide) rfl (fun _ => rfl)
  · intro i hi
    interval_cases i <;> norm_num [third]
  intro i hi
  interval_cases i
  · apply row (fixed_left f (a:=0) (b:=1/8) (by norm_num) (by norm_num))
      <;> norm_num [third,right_shift]
  · apply row (fixed_left f (a:=1/8) (b:=3/8) (by norm_num) (by norm_num))
      <;> norm_num [third,right_shift]
  · apply row (fixed_left f (a:=3/8) (b:=1/2) (by norm_num) (by norm_num))
      <;> norm_num [third,right_shift]
  · apply row (lift_span hf.1) <;> norm_num [third,right_shift]
  · apply row (lift_span hf.2.1) <;> norm_num [third,right_shift]
  · apply row (lift_span hf.2.2) <;> norm_num [third,right_shift]

/-- The three equations for the same pair of interval generators. -/
theorem translation_identities {f : F} (hf : Rot f) :
    (translate shiftHalf * periodize f)^3 = translate (1+1) ∧
    (translate shiftQuarter * periodize f)^5 = translate (1+1) ∧
    (translate shiftFiveEighths * periodize (liftRight f))^3 = translate (1+1) :=
  ⟨half_cube hf, quarter_fifth hf, right_cube hf⟩


/-- The value of a real character on any dyadic translation is fixed by
its value on the unit translation. -/
theorem translation_value (χ : T → ℝ) (h : ∀ x y, χ (x*y) = χ x + χ y) (a : D) :
    χ (translate a) = ((a:ℚ):ℝ) * χ (translate 1) := by
  have hadd (u v : D) : χ (translate (u+v)) = χ (translate u) + χ (translate v) := by
    rw [← h]
    apply congrArg χ
    apply t_ext
    intro y _ _
    change y + (u+v) = y + v + u
    ring
  let η : D →+ ℝ := {
    toFun := fun b => χ (translate b)
    map_add' := hadd
    map_zero' := by
      have hz := hadd 0 0
      rw [zero_add] at hz
      linarith }
  obtain ⟨n,z,he⟩ := clear_denominator a
  have hz : (2^n:ℕ) • a = z • (1:D) := by
    rw [nsmul_eq_mul,zsmul_eq_mul,mul_one]
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_natCast,Subring.coe_intCast,mul_comm]
    push_cast
    exact he
  have he' : ((a:ℚ):ℝ) * 2^n = (z:ℝ) := by exact_mod_cast he
  have hu := congrArg η hz
  rw [map_nsmul,map_zsmul,nsmul_eq_mul,zsmul_eq_mul] at hu
  push_cast at hu
  change η a = ((a:ℚ):ℝ) * η 1
  apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0))
  rw [hu,← he']
  ring

/-- The two expressions for the character value at the first generator
are $a/6$ and $3a/20$, with $a$ its value at the unit shift. -/
theorem rotation_values (χ : T → ℝ) (h : ∀ x y, χ (x*y) = χ x + χ y)
    {f : F} (hf : Rot f) :
    χ (periodize f) = χ (translate 1) / 6 ∧
    χ (periodize f) = 3 * χ (translate 1) / 20 := by
  obtain ⟨h₁,h₂,_⟩ := translation_identities hf
  have hc := congrArg χ h₁
  have he := congrArg χ h₂
  have a := translation_value χ h shiftHalf
  have b := translation_value χ h shiftQuarter
  rw [half_shift] at a
  rw [quarter_shift] at b
  have htwo : χ (translate (1+1)) = χ (translate 1) + χ (translate 1) := by
    rw [← h]
    exact congrArg χ (t_ext (fun x _ _ => (add_assoc x 1 1).symm))
  simp only [show 3=2+1 from rfl, show 5=4+1 from rfl, pow_succ, pow_zero, one_mul,
    htwo,h] at hc he
  norm_num at a b
  constructor <;> linarith

/-- Section 9, derived from the lifted table without using the earlier
interval-by-interval power identities. -/
theorem no_lift_character (χ : T → ℝ) (h : ∀ x y, χ (x*y) = χ x + χ y)
    (x : T) : χ x = 0 := by
  obtain ⟨f,hf⟩ := rotation
  obtain ⟨ha,hb⟩ := rotation_values χ h hf
  have hunit : χ (translate 1) = 0 := by linarith
  have htr (s : D) : χ (translate s) = 0 := by
    rw [translation_value χ h s, hunit, mul_zero]
  have hfR : χ (periodize (liftRight f)) = 0 := by
    have eq := congrArg χ (right_cube hf)
    simp only [show 3=2+1 from rfl,pow_succ,pow_zero,one_mul,h,htr] at eq
    linarith
  let ρ : F →* Multiplicative ℝ := {
    toFun := fun g => Multiplicative.ofAdd (χ (periodize g))
    map_one' := by
      have ho : χ 1 = 0 := by
        have he := h 1 1
        rw [one_mul] at he
        linarith
      rw [map_one,ho]
      rfl
    map_mul' := by
      intro g k
      rw [map_mul,h]
      rfl }
  have hsub : RotSub f ≤ ρ.ker := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    change χ (periodize z) = 0
    rcases hz with hz|hz
    · rw [show z = f from hz,ha,hunit,zero_div]
    · rw [show z = liftRight f from hz,hfR]
  obtain ⟨g,hg⟩ := periodize_range (translate (-x.val 0) * x) (by
    change x.val 0 + -x.val 0 = 0
    exact add_neg_cancel _)
  have hz : χ (periodize g) = 0 := hsub (generated_by_rotation hf g)
  rwa [hg,h,htr,zero_add] at hz

end
end Schesler.Circle.Endpoints
