/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsColor
public import RipsDiagram

@[expose] public section


open Set Metric
namespace Schesler.Rips
noncomputable section
open scoped Classical
open FlagSpace

variable {I : Type} [Fintype I] {E : I → I → Prop} {m : ℕ}

/-- Parameterize every face using its common ambient coordinate system.
Coincident colored vertices cause no problem for the barycentric chart. -/
theorem param {G : Type} [Group G] {k : ℕ} [LinearOrder (Colored G k)]
    {S : Set G} (w : I → Colored G k)
    (hw : ∀ i j, E i j → E j i → ColorRel S (w i) (w j))
    (hne : Nonempty (Colored G k)) :
    ∃ p : (I → ℝ) → Realization (ColorRel (k:=k) S),
      ContinuousOn p (Region E m) ∧
      ∀ l : List I, l.length ≤ m → Small E l → ∀ x ∈ Face l,
        (supp (p x)).card ≤ m ∧ (∀ v ∈ supp (p x), ∃ i ∈ l, w i = v) := by
  let b (x : ↥(Region E m)) : Weights (ColorRel S) w := ⟨x.val,by
    obtain ⟨l,_,hl,hx⟩ := x.property
    exact ⟨hx.1,hx.2.1,fun i j hi hj => hw i j
      (hl i (hx.2.2 i hi) j (hx.2.2 j hj)) (hl j (hx.2.2 j hj) i (hx.2.2 i hi))⟩⟩
  let p (x : I → ℝ) := if h : x ∈ Region E m then chart (ColorRel S) w (b ⟨x,h⟩)
    else vertex hne.some (R:=ColorRel S) (.inl rfl)
  refine ⟨p,?_,?_⟩
  · have cb : Continuous b := continuous_param fun i => (continuous_apply i).comp continuous_subtypeVal
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (continuous_chart.comp cb).congr
    intro x
    exact (show p x.val = chart (ColorRel S) w (b x) from dite_eq_left x.property).symm
  intro l hl hs x hx
  have hr : x ∈ Region E m := ⟨l,hl,hs,hx⟩
  have h (v) (hv : v ∈ supp (p x)) : ∃ i ∈ l, w i = v := by
    rw [show p x = chart (ColorRel S) w (b ⟨x,hr⟩) from dite_eq_left hr] at hv
    obtain ⟨i,he,hi⟩ := coeff_source (b ⟨x,hr⟩) ((mem_supp _ _).mp hv)
    exact ⟨i,hx.2.2 i hi,he⟩
  have hsub : supp (p x) ⊆ l.toFinset.image w := by
    intro v hv
    obtain ⟨i,hi,he⟩ := h v hv
    exact Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,he⟩
  exact ⟨(Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (l.toFinset_card_le.trans hl)),h⟩

theorem region_compact (E : I → I → Prop) (m : ℕ) : IsCompact (Region E m) := by
  let J := {s : Finset I // ∃ l : List I, l.length ≤ m ∧ Small E l ∧ s = l.toFinset}
  let A (s : J) : Set (I → ℝ) := Icc 0 1 ∩
    ({x | ∑ i, x i = 1} ∩ {x | ∀ i, i ∉ s.val → x i = 0})
  have he : Region E m = ⋃ s, A s := by
    ext x
    constructor
    · rintro ⟨l,hl,hs,hx⟩
      refine mem_iUnion.mpr ⟨⟨l.toFinset,l,hl,hs,rfl⟩,⟨hx.1,?_⟩,hx.2.1,?_⟩
      · intro i
        have le : x i ≤ ∑ j, x j := Finset.single_le_sum (f:=x) (fun j _ => hx.1 j)
          (Finset.mem_univ i)
        exact le.trans_eq hx.2.1
      · exact fun i hi => by_contra fun he => hi (List.mem_toFinset.mpr (hx.2.2 i he))
    intro hx
    obtain ⟨s,hx⟩ := mem_iUnion.mp hx
    obtain ⟨l,hl,hs,he⟩ := s.property
    refine ⟨l,hl,hs,hx.1.1,hx.2.1,fun i hi => ?_⟩
    have hm : i ∈ s.val := by_contra fun hn => hi (hx.2.2 i hn)
    exact List.mem_toFinset.mp (he ▸ hm)
  rw [he]
  have hc (s : J) : IsClosed {x : I → ℝ | ∀ i, i ∉ s.val → x i = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  exact isCompact_iUnion fun s => isCompact_Icc.inter_right
    ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
      (hc s))

set_option maxHeartbeats 500000 in
theorem leb {Y : Type} [TopologicalSpace Y] {p : unitInterval × (I → ℝ) → Y}
    (cp : ContinuousOn p (Set.univ ×ˢ Region E m))
    (U : Y → Set Y) (o : ∀ y, IsOpen (U y)) (u : ∀ y, y ∈ U y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Set.univ ×ˢ Region E m, ∀ y ∈ Set.univ ×ˢ Region E m,
      dist x y < ε → ∃ z, p x ∈ U z ∧ p y ∈ U z := by
  let K := (Set.univ : Set unitInterval) ×ˢ Region E m
  have hk : IsCompact K := isCompact_univ.prod (region_compact E m)
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let A (y : Y) : Set ↥K := K.domRestrict p ⁻¹' U y
  have ho (y : Y) : IsOpen (A y) := (o y).preimage (continuousOn_iff_continuous_domRestrict.mp cp)
  have hu : Set.univ ⊆ ⋃ y, A y := fun x _ => mem_iUnion.mpr ⟨p x.val,u _⟩
  obtain ⟨ε,hε,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hu
  refine ⟨ε,hε,fun x hx y hy hxy => ?_⟩
  obtain ⟨z,hz⟩ := h ⟨x,hx⟩ (mem_univ _)
  have hy' : (⟨y,hy⟩ : ↥K) ∈ ball (⟨x,hx⟩ : ↥K) ε := by
    rw [mem_ball,dist_comm]
    exact hxy
  have h1 : (⟨x,hx⟩ : ↥K) ∈ A z := hz (mem_ball_self hε)
  have h2 : (⟨y,hy⟩ : ↥K) ∈ A z := hz hy'
  exact ⟨z,h1,h2⟩

end
end Schesler.Rips
