/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import PrismProduct

@[expose] public section


open Metric Set

namespace Schesler.Prism
noncomputable section

variable {X Y S : Type} {j : ℕ}

def inside (x : Disk j) (h : ‖x.val‖ ≤ 1/2) : Disk j :=
  ⟨(2 : ℝ) • x.val,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith)⟩

def outside (x : Disk j) (h : 1/2 ≤ ‖x.val‖) : Rim j :=
  ⟨‖x.val‖⁻¹ • x.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (by linarith : ‖x.val‖ ≠ 0)])⟩

def clock (x : Disk j) (h : 1/2 ≤ ‖x.val‖) : unitInterval :=
  ⟨2 - 2 * ‖x.val‖,by constructor <;> linarith [mem_closedBall_zero_iff.mp x.property]⟩

/-- Compress a disk map to the half-radius cube and append a boundary
homotopy in the remaining collar, running from time one to time zero. -/
def collar (f : Disk j → X) (H : Rim j → unitInterval → X) (x : Disk j) : X :=
  if h : 1/2 ≤ ‖x.val‖ then H (outside x h) (clock x h) else f (inside x (le_of_not_ge h))

theorem collar_boundary (f : Disk j → X) (H : Rim j → unitInterval → X) (x : Rim j) :
    collar f H (inc x) = H x 0 := by
  have he : ‖(inc x).val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hh : 1/2 ≤ ‖(inc x).val‖ := by linarith
  have ho : outside (inc x) hh = x := Subtype.ext (by
    change ‖(inc x).val‖⁻¹ • (inc x).val = x.val
    rw [he,inv_one,one_smul]; rfl)
  have hc : clock (inc x) hh = 0 := Subtype.ext (by
    change 2 - 2 * ‖(inc x).val‖ = 0
    rw [he];ring)
  rw [collar,dite_eq_left hh,ho,hc]

theorem collar_natural (g : X → Y) (f : Disk j → X) (H : Rim j → unitInterval → X)
    (x : Disk j) : g (collar f H x) = collar (g ∘ f) (fun a t => g (H a t)) x := by
  unfold collar
  split <;> rfl

theorem collar_continuous [TopologicalSpace S] [TopologicalSpace X]
    (f : S → Disk j → X) (H : S → Rim j → unitInterval → X)
    (cf : Continuous (fun p : S × Disk j => f p.1 p.2))
    (ch : Continuous (fun p : S × Rim j × unitInterval => H p.1 p.2.1 p.2.2))
    (eh : ∀ s x, H s x 1 = f s (inc x)) :
    Continuous (fun p : S × Disk j => collar (f p.1) (H p.1) p.2) := by
  let A := {p : S × Disk j | ‖p.2.val‖ ≤ 1/2}
  let B := {p : S × Disk j | 1/2 ≤ ‖p.2.val‖}
  have cv : Continuous (fun p : S × Disk j => p.2.val) := continuous_subtypeVal.comp continuous_snd
  have ca : IsClosed A := isClosed_le cv.norm continuous_const
  have cb : IsClosed B := isClosed_le continuous_const cv.norm
  have eq : A ∪ B = univ := Set.eq_univ_of_forall fun p => le_total ‖p.2.val‖ (1/2)
  apply continuousOn_univ.mp
  rw [← eq]
  refine ContinuousOn.union_of_isClosed ?_ ?_ ca cb
  · rw [continuousOn_iff_continuous_domRestrict]
    let a (p : A) := inside p.val.2 p.property
    have c : Continuous a :=
      ((continuous_const (y := (2:ℝ))).smul (cv.comp (continuous_subtypeVal (p := (· ∈ A))))).subtype_mk _
    refine (cf.comp ((continuous_fst.comp continuous_subtypeVal).prodMk c)).congr ?_
    intro p
    change f p.val.1 (inside p.val.2 p.property) = collar (f p.val.1) (H p.val.1) p.val.2
    rw [collar]
    split
    next h =>
      have e : ‖p.val.2.val‖ = 1/2 := le_antisymm p.property h
      have ec : clock p.val.2 h = 1 := Subtype.ext (by
        change 2 - 2 * ‖p.val.2.val‖ = 1
        rw [e];ring)
      have eo : inc (outside p.val.2 h) = inside p.val.2 p.property := Subtype.ext (by
        change ‖p.val.2.val‖⁻¹ • p.val.2.val = (2 : ℝ) • p.val.2.val
        rw [e];norm_num)
      rw [ec,eh,eo]
    next => rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    let b (p : B) := outside p.val.2 p.property
    let t (p : B) := clock p.val.2 p.property
    have cv' : Continuous (fun p : B => p.val.2.val) := cv.comp continuous_subtypeVal
    have cn (p : B) : ‖p.val.2.val‖ ≠ 0 := by
      have : 1/2 ≤ ‖p.val.2.val‖ := p.property
      linarith
    have c : Continuous b := ((cv'.norm.inv₀ cn).smul cv').subtype_mk _
    have ct : Continuous t := (continuous_const.sub (continuous_const.mul cv'.norm)).subtype_mk _
    refine (ch.comp ((continuous_fst.comp continuous_subtypeVal).prodMk (c.prodMk ct))).congr ?_
    intro p
    change H p.val.1 (b p) (t p) = collar (f p.val.1) (H p.val.1) p.val.2
    rw [collar,dite_eq_left (show 1/2 ≤ ‖p.val.2.val‖ from p.property)]

end
end Schesler.Prism
