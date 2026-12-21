/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaTransfer

@[expose] public section


open Function Topology Set
namespace Schesler.FiniteCellAction
noncomputable section

variable {G Y : Type} [Group G] [TopologicalSpace Y] [T2Space Y]
    {cw : CWComplex (univ : Set Y)} {r : G → Y → Y} {m : ℕ}

omit [T2Space Y] in
/-- Translate a point into a fixed compact set by a choice depending only on its orbit.
Freeness makes the resulting group label equivariant. -/
private theorem orbit_label (hr : FiniteCellAction G cw r)
    {K : Set Y} (rep : ∀ y : Y, ∃ g : G, ∃ x ∈ K, r g x = y) :
    ∃ l : Y → G, (∀ g x, l (r g x) = g * l x) ∧ ∀ x, x ∈ r (l x) '' K := by
  let P (x y : Y) := y ∈ K ∧ ∃ g, r g y = x
  have ex (x) : ∃ y, P x y := by
    obtain ⟨g,y,hy,e⟩ := rep x
    exact ⟨y,hy,g,e⟩
  let a (x) := Classical.choose (ex x)
  have ha (x) : P x (a x) := Classical.choose_spec (ex x)
  choose l hl using fun x => (ha x).2
  refine ⟨l,?_,fun x => ⟨a x,(ha x).1,hl x⟩⟩
  intro g x
  have eq : P (r g x) = P x := by
    funext y
    apply propext
    constructor
    · rintro ⟨hy,b,e⟩
      exact ⟨hy,g⁻¹*b,by rw [hr.2.1,e,← hr.2.1,inv_mul_cancel,hr.1]⟩
    · rintro ⟨hy,b,e⟩
      exact ⟨hy,g*b,by rw [hr.2.1,e]⟩
  have ea : a (r g x) = a x := by unfold a; congr 1
  have h := hl (r g x)
  rw [ea] at h
  have ey : r (g * l x) (a x) = r (l (r g x)) (a x) := by rw [hr.2.1,hl,h]
  exact inv_mul_eq_one.mp (hr.2.2.2.1 _ (a x) (by
    rw [hr.2.1,ey,← hr.2.1,inv_mul_cancel,hr.1]))

/-- The complement of the union of all translates missing a given point is open.
Properness lets us check closedness on each characteristic disk separately. -/
private theorem open_star (hr : FiniteCellAction G cw r)
    {K : Set Y} (hK : IsCompact K) (x : Y) :
    IsOpen (⋃ g ∈ {g | x ∉ r g '' K}, r g '' K)ᶜ := by
  apply isOpen_compl_iff.mpr
  apply (CWComplex.closed (univ : Set Y) _ (subset_univ _)).mpr
  intro n i
  let C := CWComplex.closedCell (C := (univ : Set Y)) n i
  have hc : IsCompact C := CWComplex.isCompact_closedCell
  let T := {g | ∃ y ∈ K ∪ C, r g y ∈ K ∪ C}
  have ht : T.Finite := hr.2.2.2.2.1 _ (hK.union hc)
  have he : (⋃ g ∈ {g | x ∉ r g '' K}, r g '' K) ∩ C =
      (⋃ g ∈ T ∩ {g | x ∉ r g '' K}, r g '' K) ∩ C := by
    ext y
    constructor
    · rintro ⟨h,hy⟩
      obtain ⟨g,hg,z,hz,rfl⟩ := mem_iUnion₂.mp h
      exact ⟨mem_iUnion₂.mpr ⟨g,⟨⟨z,.inl hz,.inr hy⟩,hg⟩,z,hz,rfl⟩,hy⟩
    · rintro ⟨h,hy⟩
      obtain ⟨g,hg,k⟩ := mem_iUnion₂.mp h
      exact ⟨mem_iUnion₂.mpr ⟨g,hg.2,k⟩,hy⟩
  rw [he]
  exact ((ht.inter_of_left _).isClosed_biUnion fun g _ =>
    (hK.image (hr.2.2.1 g)).isClosed).inter hc.isClosed

/-- In a cocompact free cellular action, labels of nearby points differ by elements
of a fixed finite set. On compact sets there are only finitely many labels, and a
continuous equivariant height is uniformly close to the character of the label. -/
theorem coarse_label (hr : FiniteCellAction G cw r)
    (hd : ∀ i > m, IsEmpty (cw.cell i)) {h : Y → ℝ} {χ : G → ℝ}
    (ch : Continuous h) (he : ∀ g y, h (r g y) = χ g + h y) :
    ∃ (l : Y → G) (U : Y → Set Y) (S : Set G) (b : ℝ),
      (∀ g x, l (r g x) = g * l x) ∧ (∀ x, IsOpen (U x)) ∧ (∀ x, x ∈ U x) ∧
      S.Finite ∧ (∀ x, ∀ y ∈ U x, ∀ z ∈ U x, (l y)⁻¹ * l z ∈ S) ∧ 0 ≤ b ∧
      (∀ x, |χ (l x) - h x| ≤ b) ∧ (∀ K, IsCompact K → (l '' K).Finite) := by
  obtain ⟨K,hK,rep⟩ := hr.compact_reps hd
  obtain ⟨l,hl,hlK⟩ := orbit_label hr rep
  obtain ⟨b,hb⟩ := hK.bddAbove_image ch.abs.continuousOn
  let U (x) := (⋃ g ∈ {g | x ∉ r g '' K}, r g '' K)ᶜ
  have mem (x y) (hy : y ∈ U x) : x ∈ r (l y) '' K :=
    by_contra fun h => hy (mem_iUnion₂.mpr ⟨_,h,hlK y⟩)
  refine ⟨l,U,_,max b 0,hl,open_star hr hK,?_,hr.2.2.2.2.1 K hK,?_,le_max_right _ _,?_,?_⟩
  · intro x hx
    obtain ⟨g,hg,k⟩ := mem_iUnion₂.mp hx
    exact hg k
  · intro x y hy z hz
    obtain ⟨a,ha,ea⟩ := mem x y hy
    obtain ⟨c,hc,ec⟩ := mem x z hz
    refine ⟨c,hc,?_⟩
    rw [hr.2.1,ec,← ea,← hr.2.1,inv_mul_cancel,hr.1]
    exact ha
  · intro x
    obtain ⟨a,ha,ea⟩ := hlK x
    have eh := he (l x) a
    rw [ea] at eh
    rw [eh,sub_add_cancel_left,abs_neg]
    exact le_max_of_le_left (hb ⟨a,ha,rfl⟩)
  · intro C hc
    apply (hr.2.2.2.2.1 _ (hK.union hc)).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,ea⟩ := hlK x
    exact ⟨a,.inl ha,.inr (ea.symm ▸ hx)⟩

end
end Schesler.FiniteCellAction
