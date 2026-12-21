module
public import CoverAction
@[expose] public section

open Topology Function Set Metric Topology.CWComplex

namespace Schesler
noncomputable section
namespace QuotientCells

variable {E G : Type} [TopologicalSpace E] [Group G]
    {cw : CWComplex (univ : Set E)} {t : ℝ} {A B : Set E}

/-- Enlarge a seed set radially into collars of higher-dimensional cells.
The gap at radius t prevents collars from meeting unrelated seed points. -/
private inductive Tube (cw : CWComplex (univ : Set E)) (t : ℝ) (A : Set E) : E → Prop
  | seed (n : ℕ) (i : cw.cell n) (x : Fin n → ℝ) (hx : ‖x‖ < t)
      (ha : cw.map n i x ∈ A) : Tube cw t A (cw.map n i x)
  | collar (n : ℕ) (i : cw.cell n) (x : Fin n → ℝ) (h₁ : ‖x‖ < 1)
      (hx : t < ‖x‖) (hb : Tube cw t A (cw.map n i (‖x‖⁻¹ • x))) :
      Tube cw t A (cw.map n i x)

private theorem unique_coord {n k : ℕ} {i : cw.cell n} {j : cw.cell k}
    {x : Fin n → ℝ} {y : Fin k → ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (he : cw.map n i x = cw.map k j y) :
    ‖x‖ = ‖y‖ ∧ cw.map n i (‖x‖⁻¹ • x) = cw.map k j (‖y‖⁻¹ • y) := by
  have e : (⟨n,i⟩ : (Σ l, cw.cell l)) = ⟨k,j⟩ :=
    CWComplex.eq_of_not_disjoint_openCell (C := (univ : Set E)) (j := i) (i := j)
      (not_disjoint_iff.mpr ⟨_,⟨x,mem_ball_zero_iff.mpr hx,he⟩,
        ⟨y,mem_ball_zero_iff.mpr hy,rfl⟩⟩)
  obtain ⟨rfl,hij⟩ := Sigma.mk.inj e
  cases eq_of_heq hij
  have eq : x = y := (cw.map n i).injOn
    (by rw [cw.source_eq]; exact mem_ball_zero_iff.mpr hx)
    (by rw [cw.source_eq]; exact mem_ball_zero_iff.mpr hy) he
  subst y
  exact ⟨rfl,rfl⟩

private theorem tube_iff {n : ℕ} (i : cw.cell n) (x : Fin n → ℝ) (ht : t < 1)
    (hx : ‖x‖ ≤ 1) : Tube cw t A (cw.map n i x) ↔
      (‖x‖ < t ∧ cw.map n i x ∈ A) ∨
      (t < ‖x‖ ∧ Tube cw t A (cw.map n i (‖x‖⁻¹ • x))) := by
  rcases hx.eq_or_lt with h|h
  · rw [h,inv_one,one_smul,or_iff_right (fun a => ht.not_gt a.1), and_iff_right ht]
  constructor
  · generalize he : cw.map n i x = z
    intro hz
    cases hz with
    | seed k j y hy ha =>
      exact .inl ⟨(unique_coord h (hy.trans ht) he).1.trans_lt hy,ha⟩
    | collar k j y hy ht' hb =>
      obtain ⟨eq,eb⟩ := unique_coord h hy he
      exact .inr ⟨eq.symm ▸ ht',eb.symm ▸ hb⟩
  · rintro (⟨lt,ha⟩ | ⟨lt,hb⟩)
    · exact .seed n i x lt ha
    · exact .collar n i x h lt hb

private theorem tube_disjoint (ht : t < 1) (h : Disjoint A B)
    {z : E} (ha : Tube cw t A z) (hb : Tube cw t B z) : False := by
  induction ha with
  | seed n i x hx hxA =>
    rcases (tube_iff i x ht (hx.trans ht).le).mp hb with h'|h'
    · exact disjoint_left.mp h hxA h'.2
    · exact hx.not_gt h'.1
  | collar n i x hx hlt _ ih =>
    rcases (tube_iff i x ht hx.le).mp hb with h'|h'
    · exact hlt.not_gt h'.1
    · exact ih h'.2

private theorem sphere_normalize {n : ℕ} (x : Fin n → ℝ) (hx : 0 < ‖x‖) :
    ‖x‖⁻¹ • x ∈ sphere (0 : Fin n → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
    inv_mul_cancel₀ hx.ne']

private theorem tube_image (h0 : 0 < t) (ht : t < 1) (q : E → E)
    (hq : ∀ n (i : cw.cell n), ∃ j : cw.cell n, ∀ x ∈ closedBall 0 1,
      q (cw.map n i x) = cw.map n j x) {z : E} (hz : Tube cw t A z) :
    Tube cw t (q '' A) (q z) := by
  induction hz with
  | seed n i x hx ha =>
    obtain ⟨j,hj⟩ := hq n i
    have e := hj x (mem_closedBall_zero_iff.mpr (hx.trans ht).le)
    rw [e]
    exact .seed n j x hx ⟨_,ha,e⟩
  | collar n i x hx hl _ ih =>
    obtain ⟨j,hj⟩ := hq n i
    rw [hj x (mem_closedBall_zero_iff.mpr hx.le)]
    rw [hj _ (sphere_subset_closedBall (sphere_normalize _ (h0.trans hl)))] at ih
    exact .collar n j x hx hl ih

variable [T2Space E]

/-- Openness is tested on closed characteristic disks. In each such disk
the two open parts are the original seed and a radial preimage of the
part already constructed on the attaching sphere. -/
private theorem tube_open (h0 : 0 < t) (ht : t < 1)
    (ha : ∀ n (i : cw.cell n), IsOpen (ball 0 t ∩ (cw.map n i) ⁻¹' A)) :
    IsOpen {x | Tube cw t A x} := by
  let W := {x | Tube cw t A x}
  apply isClosed_compl_iff.mp
  apply cw.closed' _ (subset_univ _)
  intro n i
  induction n using Nat.case_strong_induction_on with
  | zero =>
    change IsClosed (Wᶜ ∩ closedCell (C := (univ : Set E)) 0 i)
    rw [CWComplex.closedCell_zero_eq_singleton]
    exact isClosed_inter_singleton
  | succ n ih =>
    let f := cw.map (n+1) i
    let S := cellFrontier (C := (univ : Set E)) (n+1) i
    have hS : IsClosed (Wᶜ ∩ S) :=
      CWComplex.isClosed_inter_cellFrontier_succ_of_le_isClosed_inter_closedCell
        (C := (univ : Set E)) ih i
    let shell := {x : Fin (n+1) → ℝ | t < ‖x‖}
    let p : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) := fun x => ‖x‖⁻¹ • x
    have hp : ContinuousOn p shell :=
      (continuous_norm.continuousOn.inv₀ (fun _ hx => (h0.trans hx).ne')).smul
        continuous_id.continuousOn
    have hp' (x : Fin (n+1) → ℝ) (hx : x ∈ shell) : p x ∈ sphere 0 1 :=
      sphere_normalize _ (h0.trans hx)
    have c : ContinuousOn (f ∘ p) shell := (cw.continuousOn (n+1) i).comp hp
      (fun x hx => sphere_subset_closedBall (hp' x hx))
    let U := (ball 0 t ∩ f ⁻¹' A) ∪ (shell ∩ (f ∘ p) ⁻¹' (Wᶜ ∩ S)ᶜ)
    have hU : IsOpen U := (ha _ _).union (c.isOpen_inter_preimage
      (isOpen_lt continuous_const continuous_norm) hS.isOpen_compl)
    let b := (closedBall 0 1).domRestrict f
    have cb : Continuous b := (cw.continuousOn (n+1) i).domRestrict
    have eq : b ⁻¹' W = Subtype.val ⁻¹' U := by
      ext x
      change Tube cw t A (cw.map (n+1) i x.val) ↔
        (x.val ∈ ball 0 t ∧ f x.val ∈ A) ∨
        (x.val ∈ shell ∧ f (p x.val) ∉ (Wᶜ ∩ S))
      rw [tube_iff _ _ ht (mem_closedBall_zero_iff.mp x.property),mem_ball_zero_iff]
      refine or_congr Iff.rfl (and_congr_right fun hx => ?_)
      have hs : f (p x.val) ∈ S := ⟨_,hp' x.val hx,rfl⟩
      change f (p x.val) ∈ W ↔ ¬(f (p x.val) ∉ W ∧ f (p x.val) ∈ S)
      simp [hs]
    have hb : IsClosed (b ⁻¹' Wᶜ) := by
      rw [preimage_compl, eq]
      exact (hU.preimage continuous_subtypeVal).isClosed_compl
    have rb : range b = f '' closedBall 0 1 := by
      ext z
      exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
    change IsClosed (Wᶜ ∩ f '' closedBall 0 1)
    rw [← rb, ← image_preimage_eq_inter_range]
    exact cb.isClosedMap _ hb


private theorem single_tube_open (h0 : 0 < t) (ht : t < 1)
    {n : ℕ} (i : cw.cell n) {U : Set E} (hU : IsOpen U) :
    IsOpen {x | Tube cw t (openCell (C := (univ : Set E)) n i ∩ U) x} := by
  apply tube_open h0 ht
  intro k j
  let O := openCell (C := (univ : Set E)) n i
  let P := openCell (C := (univ : Set E)) k j
  have mem (x : Fin k → ℝ) (hx : x ∈ ball 0 t) : cw.map k j x ∈ P :=
    ⟨x,ball_subset_ball ht.le hx,rfl⟩
  by_cases h : Disjoint P O
  · have he : ball 0 t ∩ (cw.map k j) ⁻¹' (O ∩ U) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,ho,_⟩
      exact disjoint_left.mp h (mem x hx) ho
    rw [he]
    exact isOpen_empty
  · obtain ⟨rfl,hij⟩ := Sigma.mk.inj (CWComplex.eq_of_not_disjoint_openCell h)
    cases eq_of_heq hij
    have he : ball 0 t ∩ (cw.map k j) ⁻¹' (P ∩ U) =
        ball 0 t ∩ (cw.map k j) ⁻¹' U := by
      ext x
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem x h.1,h.2⟩⟩
    rw [he]
    exact ((cw.continuousOn k j).mono ((ball_subset_ball ht.le).trans
      ball_subset_closedBall)).isOpen_inter_preimage isOpen_ball hU

omit [T2Space E] in
private theorem point_in_cell (cw : CWComplex (univ : Set E)) (x : E) :
    ∃ n, ∃ i : cw.cell n, ∃ a : Fin n → ℝ, ‖a‖ < 1 ∧ cw.map n i a = x := by
  have h : x ∈ ⋃ n, ⋃ i : cell (univ : Set E) n, openCell (C := (univ : Set E)) n i := by
    rw [CWComplex.iUnion_openCell_eq_complex (C := (univ : Set E))]
    exact mem_univ _
  obtain ⟨n,i,a,ha,he⟩ := mem_iUnion₂.mp h
  exact ⟨n,i,a,mem_ball_zero_iff.mp ha,he⟩

omit [Group G] in
/-- Around x and y choose neighborhoods whose only possible transporters
already send x to y. Compactness is used solely for the two chosen closed
cells, and no local compactness of the entire CW complex is assumed. -/
theorem separate (cw : CWComplex (univ : Set E)) (r : G → E → E)
    (hc : ∀ g, Continuous (r g))
    (hp : ∀ K : Set E, IsCompact K → {g | ∃ x ∈ K, r g x ∈ K}.Finite)
    (ht : ∀ g n (i : cw.cell n), ∃ j : cw.cell n, ∀ x ∈ closedBall 0 1,
      r g (cw.map n i x) = cw.map n j x) (x y : E) :
    ∃ U V : Set E, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
      ∀ g : G, ∀ z ∈ U, r g z ∈ V → r g x = y := by
  classical
  obtain ⟨n,i,a,ha,rfl⟩ := point_in_cell cw x
  obtain ⟨k,j,b,hb,rfl⟩ := point_in_cell cw y
  let x := cw.map n i a
  let y := cw.map k j b
  let P := openCell (C := (univ : Set E)) n i
  let Q := openCell (C := (univ : Set E)) k j
  let K := closedCell (C := (univ : Set E)) n i ∪ closedCell (C := (univ : Set E)) k j
  have hK : IsCompact K := CWComplex.isCompact_closedCell.union CWComplex.isCompact_closedCell
  have hPK : P ⊆ K := (CWComplex.openCell_subset_closedCell (C := (univ : Set E)) n i).trans subset_union_left
  have hQK : Q ⊆ K := (CWComplex.openCell_subset_closedCell (C := (univ : Set E)) k j).trans subset_union_right
  let S := {g | ∃ z ∈ K, r g z ∈ K}
  have : Finite S := (hp K hK).to_subtype
  have sep (g : S) : ∃ U V : Set E, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧
      ∀ z ∈ U, r g.val z ∈ V → r g.val x = y := by
    by_cases e : r g.val x = y
    · exact ⟨univ,univ,isOpen_univ,mem_univ _,isOpen_univ,mem_univ _,fun _ _ _ => e⟩
    obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation e
    exact ⟨r g.val ⁻¹' U,V,hU.preimage (hc _),hx,hV,hy,fun _ hu hv =>
      (disjoint_left.mp hd hu hv).elim⟩
  choose U V hU hx hV hy hs using sep
  let A := P ∩ ⋂ g : S, U g
  let B := Q ∩ ⋂ g : S, V g
  have bad (g : G) (h : r g x ≠ y) : Disjoint (r g '' A) B := by
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hv
    let s : S := ⟨g,z,hPK hz.1,hQK hv.1⟩
    exact h (hs s z (mem_iInter.mp hz.2 s) (mem_iInter.mp hv.2 s))
  obtain ⟨t,hl,hu⟩ := exists_between (max_lt ha hb)
  obtain ⟨ha',hb'⟩ := max_lt_iff.mp hl
  have h0 := (norm_nonneg _).trans_lt ha'
  refine ⟨{z | Tube cw t A z},{z | Tube cw t B z},
    single_tube_open h0 hu i (isOpen_iInter_of_finite hU),
    .seed n i a ha' ⟨⟨a,mem_ball_zero_iff.mpr ha,rfl⟩,mem_iInter.mpr hx⟩,
    single_tube_open h0 hu j (isOpen_iInter_of_finite hV),
    .seed k j b hb' ⟨⟨b,mem_ball_zero_iff.mpr hb,rfl⟩,mem_iInter.mpr hy⟩,?_⟩
  intro g z hz hv
  by_contra h
  exact tube_disjoint hu (bad g h) (tube_image h0 hu _ (ht g) hz) hv

end QuotientCells

/-- A free cellular action on a contractible CW complex with finite
transporters of compact sets gives a Hausdorff quotient and a universal
cover, recovering the acting group as the fundamental group. -/
theorem cellular_cover_quotient {G E : Type} [Group G] [TopologicalSpace E] [T2Space E]
    [ContractibleSpace E] (cw : CWComplex (univ : Set E)) (r : G → E → E)
    (h1 : ∀ x, r 1 x = x) (hm : ∀ g h x, r (g*h) x = r g (r h x))
    (hc : ∀ g, Continuous (r g)) (hf : ∀ g x, r g x = x → g = 1)
    (hp : ∀ K : Set E, IsCompact K → {g | ∃ x ∈ K, r g x ∈ K}.Finite)
    (ht : ∀ g n (i : cw.cell n), ∃ j : cw.cell n, ∀ x ∈ closedBall 0 1,
      r g (cw.map n i x) = cw.map n j x) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (p : E → Y), Surjective p ∧
      IsCoveringMap p ∧ (∀ x y, p x = p y ↔ ∃ g, r g x = y) ∧
      ∃ y : Y, Nonempty (FundamentalGroup Y y ≃* G) := by
  let : MulAction G E := { smul := r, one_smul := h1, mul_smul := hm }
  let Y := Quotient (MulAction.orbitRel G E)
  let p : E → Y := Quotient.mk _
  have hs := QuotientCells.separate cw r hc hp ht
  have hq : IsQuotientCoveringMap p G := {
    toIsQuotientMap := isQuotientMap_quotient_mk'
    continuous_const_smul := hc
    apply_eq_iff_mem_orbit := Quotient.eq
    disjoint := by
      intro e
      obtain ⟨U,V,hU,heU,hV,heV,H⟩ := hs e e
      refine ⟨U ∩ V,(hU.inter hV).mem_nhds ⟨heU,heV⟩,?_⟩
      rintro g ⟨_,⟨x,hx,rfl⟩,hg⟩
      exact hf g e (H g x hx.1 hg.2) }
  have rel (x y : E) : p x = p y ↔ ∃ g, r g x = y :=
    eq_comm.trans hq.apply_eq_iff_mem_orbit
  have cov := hq.isCoveringMap
  have t2 : T2Space Y := by
    constructor
    intro a b h
    obtain ⟨x,rfl⟩ := hq.surjective a
    obtain ⟨y,rfl⟩ := hq.surjective b
    obtain ⟨U,V,hU,hx,hV,hy,H⟩ := hs x y
    refine ⟨p '' U,p '' V,cov.isOpenMap _ hU,cov.isOpenMap _ hV,
      ⟨_,hx,rfl⟩,⟨_,hy,rfl⟩,disjoint_left.mpr ?_⟩
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩
    obtain ⟨g,hg⟩ := (rel u v).mp hvu.symm
    exact h ((rel x y).mpr ⟨g,H g u hu (hg.symm ▸ hv)⟩)
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  let e : p ⁻¹' {p x} := ⟨x,rfl⟩
  exact ⟨Y,inferInstance,t2,p,hq.surjective,cov,rel,p x,
    ⟨(hq.fundamentalGroupEquiv e).trans (MulEquiv.inv' G).symm⟩⟩

end
end Schesler
