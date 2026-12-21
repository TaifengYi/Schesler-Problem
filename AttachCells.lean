/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SphereLower
public import Stage
public import AttachTop

@[expose] public section


open Function Metric Topology Topology.CWComplex Set

namespace Schesler.Attachment

noncomputable section

abbrev D (k : ℕ) := ↥(closedBall (0 : Fin k → ℝ) 1)
abbrev B (k : ℕ) := ↥(ball (0 : Fin k → ℝ) 1)
abbrev S (k : ℕ) := ↥(sphere (0 : Fin k → ℝ) 1)

variable {Y I : Type} {k : ℕ} {f : I → S k → Y}

/-- The underlying set adds just the interiors of the new cells. -/
inductive Adj {Y I : Type} {k : ℕ} (f : I → S k → Y) where
  | old (y : Y)
  | new (i : I) (x : B k)

open Adj

def bi (x : B k) : D k := ⟨x.val,ball_subset_closedBall x.property⟩
def si (x : S k) : D k := ⟨x.val,sphere_subset_closedBall x.property⟩

private theorem split_disk (x : D k) : (∃ b : B k, x = bi b) ∨ (∃ s : S k, x = si s) := by
  by_cases h : x.val ∈ ball 0 1
  · exact Or.inl ⟨⟨x.val,h⟩,rfl⟩
  exact Or.inr ⟨⟨x.val,mem_sphere.mpr (le_antisymm (mem_closedBall.mp x.property)
    (not_lt.mp h))⟩,rfl⟩

open scoped Classical in
def disk (f : I → S k → Y) (i : I) (x : D k) : Adj f :=
  if h : x.val ∈ ball 0 1 then new i ⟨x.val,h⟩ else
    old (f i ⟨x.val,mem_sphere.mpr (le_antisymm (mem_closedBall.mp x.property) (not_lt.mp h))⟩)

theorem disk_b (i : I) (x : B k) : disk f i (bi x) = new i x := by
  rw [disk,dite_eq_left (show (bi x).val ∈ ball 0 1 from x.property)]
  rfl

theorem disk_s (i : I) (x : S k) : disk f i (si x) = old (f i x) := by
  have h : (si x).val ∉ ball 0 1 := not_lt.mpr (mem_sphere.mp x.property).ge
  rw [disk,dite_eq_right h]
  rfl

variable [TopologicalSpace Y]

instance : TopologicalSpace (Adj f) where
  IsOpen A := IsOpen (old ⁻¹' A) ∧ ∀ i, IsOpen (disk f i ⁻¹' A)
  isOpen_univ := by simp
  isOpen_inter U V hu hv := ⟨hu.1.inter hv.1,fun i => (hu.2 i).inter (hv.2 i)⟩
  isOpen_sUnion A h := by
    simp only [preimage_sUnion]
    exact ⟨isOpen_biUnion (fun U hu => (h U hu).1),
      fun i => isOpen_biUnion (fun U hu => (h U hu).2 i)⟩

private theorem open_test (U : Set (Adj f)) :
    IsOpen U ↔ IsOpen (old ⁻¹' U) ∧ ∀ i, IsOpen (disk f i ⁻¹' U) := Iff.rfl

private theorem closed_test (U : Set (Adj f)) :
    IsClosed U ↔ IsClosed (old ⁻¹' U) ∧ ∀ i, IsClosed (disk f i ⁻¹' U) := by
  simp only [← isOpen_compl_iff, open_test, preimage_compl]

theorem continuous_old : Continuous (old : Y → Adj f) :=
  continuous_def.mpr fun U h => ((open_test U).mp h).1

theorem continuous_disk (i : I) : Continuous (disk f i) :=
  continuous_def.mpr fun U h => ((open_test U).mp h).2 i

theorem continuous_out {Z : Type} [TopologicalSpace Z] {u : Adj f → Z}
    (h : Continuous (u ∘ old)) (v : ∀ i, Continuous (u ∘ disk f i)) : Continuous u :=
  continuous_def.mpr fun _ ha =>
    (open_test _).mpr ⟨ha.preimage h,fun i => ha.preimage (v i)⟩

theorem embed_old (hf : ∀ i, Continuous (f i)) :
    IsClosedEmbedding (old : Y → Adj f) := by
  have inj : Injective (old : Y → Adj f) := fun _ _ h => Adj.old.inj h
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_old inj ?_
  intro U hu
  rw [closed_test,Set.preimage_image_eq _ inj]
  refine ⟨hu,fun i => ?_⟩
  have e : disk f i ⁻¹' (old '' U) = si '' (f i ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      rcases split_disk x with ⟨b,rfl⟩ | ⟨s,rfl⟩
      · rw [disk_b] at he
        cases he
      · rw [disk_s] at he
        exact ⟨s,(show f i s ∈ U from (Adj.old.inj he) ▸ hy),rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨_,hs,(disk_s i s).symm⟩
  rw [e]
  exact ((hu.preimage (hf i)).isCompact.image
    (show Continuous (@si k) from continuous_subtypeVal.subtype_mk _)).isClosed

theorem embed_new (i : I) : IsOpenEmbedding (new i : B k → Adj f) := by
  have inj : Injective (new i : B k → Adj f) := fun _ _ h => (Adj.new.inj h).2
  have cb : Continuous (@bi k) := continuous_subtypeVal.subtype_mk _
  have cn : Continuous (new i : B k → Adj f) :=
    ((continuous_disk i).comp cb).congr (fun x => disk_b i x)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap cn inj ?_
  intro U hu
  apply (open_test _).mpr
  constructor
  · have e : old ⁻¹' ((new i : B k → Adj f) '' U) = ∅ := by
      ext y
      simp
    rw [e]
    exact isOpen_empty
  intro j
  by_cases h : j = i
  · subst j
    have e : disk f i ⁻¹' (new i '' U) = Subtype.val ⁻¹' (Subtype.val '' U) := by
      ext x
      constructor
      · rintro ⟨b,hb,e⟩
        rcases split_disk x with ⟨z,rfl⟩ | ⟨z,rfl⟩
        · rw [disk_b] at e
          exact ⟨b,hb,congrArg Subtype.val (Adj.new.inj e).2⟩
        · rw [disk_s] at e
          cases e
      · rintro ⟨b,hb,he⟩
        have ex : x = bi b := Subtype.ext he.symm
        rw [ex,Set.mem_preimage,disk_b]
        exact ⟨b,hb,rfl⟩
    rw [e]
    exact (isOpen_ball.isOpenMap_subtypeVal U hu).preimage continuous_subtypeVal
  · have e : disk f j ⁻¹' (new i '' U) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨b,_,he⟩
      rcases split_disk x with ⟨z,rfl⟩ | ⟨z,rfl⟩
      · rw [disk_b] at he
        exact h (Adj.new.inj he).1.symm
      · rw [disk_s] at he
        cases he
    rw [e]
    exact isOpen_empty

/-- Glue compatible maps out of the attachment. -/
theorem paste {Z : Type} [TopologicalSpace Z] (u : Y → Z) (hu : Continuous u)
    (v : I → D k → Z) (hv : ∀ i, Continuous (v i))
    (agree : ∀ i x, v i (si x) = u (f i x)) :
    ∃ w : Adj f → Z, Continuous w ∧ (∀ y, w (old y) = u y) ∧
      ∀ i x, w (disk f i x) = v i x := by
  let w : Adj f → Z
    | old y => u y
    | new i b => v i (bi b)
  have hw (i : I) (x : D k) : w (disk f i x) = v i x := by
    rcases split_disk x with ⟨b,rfl⟩|⟨s,rfl⟩
    · rw [disk_b]
    · rw [disk_s,agree]
  exact ⟨w,continuous_out hu (fun i => (hv i).congr (fun x => (hw i x).symm)),fun _ => rfl,hw⟩

theorem extend_real (hf : ∀ i, Continuous (f i)) (u : Y → ℝ) (hu : Continuous u) :
    ∃ v : Adj f → ℝ, Continuous v ∧ ∀ x, v (old x) = u x := by
  choose v cv ev using fun i => extend_disk_real (u ∘ f i) (hu.comp (hf i))
  obtain ⟨w,cw,ew,_⟩ := paste (f := f) u hu v cv ev
  exact ⟨w,cw,ew⟩

private def extendSet (U : Set Y) (V : I → Set (D k)) : Set (Adj f) :=
  {p | match p with
    | old y => y ∈ U
    | new i x => bi x ∈ V i}

private theorem extendOpen (U : Set Y) (V : I → Set (D k)) (hu : IsOpen U) (hv : ∀ i, IsOpen (V i))
    (ha : ∀ i x, si x ∈ V i ↔ f i x ∈ U) : IsOpen (extendSet (f := f) U V) := by
  refine (open_test _).mpr ⟨hu, fun i => ?_⟩
  have e : disk f i ⁻¹' extendSet U V = V i := by
    ext x
    rw [mem_preimage]
    rcases split_disk x with ⟨b,rfl⟩|⟨s,rfl⟩
    · rw [disk_b]; rfl
    · rw [disk_s,ha]; rfl
  rw [e]
  exact hv i

theorem hausdorff [T2Space Y] (hf : ∀ i, Continuous (f i)) : T2Space (Adj f) := by
  obtain ⟨ρ,cρ,r1,r2⟩ := paste (f := f) (fun _ => (1 : ℝ)) continuous_const
    (fun _ x => ‖x.val‖) (fun _ => continuous_subtypeVal.norm)
    (fun _ x => mem_sphere_zero_iff_norm.mp x.property)
  have rlt (i : I) (x : B k) : ρ (new i x) < 1 := by
    rw [← disk_b, r2]
    exact mem_ball_zero_iff.mp x.property
  have sep (x y : Adj f) (h : ρ x ≠ ρ y) :
      ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
    obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation h
    exact ⟨ρ ⁻¹' u,ρ ⁻¹' v,hu.preimage cρ,hv.preimage cρ,hx,hy,hd.preimage _⟩
  constructor
  rintro (x|⟨i,b⟩) (y|⟨j,z⟩) h
  · obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation (show x ≠ y from fun he => h (he ▸ rfl))
    choose P Q hp hq hpq he using fun i =>
      separate_disk (f i ⁻¹' U) (f i ⁻¹' V) (hu.preimage (hf i)) (hv.preimage (hf i)) (hd.preimage _)
    refine ⟨extendSet U P,extendSet V Q,extendOpen _ _ hu hp (fun i x => (he i x).1),
      extendOpen _ _ hv hq (fun i x => (he i x).2),hx,hy,?_⟩
    apply Set.disjoint_left.mpr
    intro t
    cases t with
    | old t => exact fun a b => (Set.disjoint_left.mp hd) (a := t) a b
    | new l t => exact fun a b => (Set.disjoint_left.mp (hpq l)) (a := bi t) a b
  · exact sep _ _ (by rw [r1]; exact (rlt j z).ne')
  · exact sep _ _ (by rw [r1]; exact (rlt i b).ne)
  · by_cases e : i = j
    · subst j
      obtain ⟨U,V,hu,hv,hb,hz,hd⟩ := t2_separation (show b ≠ z from fun he => h (he ▸ rfl))
      have he := embed_new (f := f) i
      exact ⟨_,_,he.isOpenMap U hu,he.isOpenMap V hv,⟨b,hb,rfl⟩,⟨z,hz,rfl⟩,
        Set.disjoint_image_of_injective he.injective hd⟩
    · refine ⟨_,_,(embed_new i).isOpenMap univ isOpen_univ,
        (embed_new j).isOpenMap univ isOpen_univ,⟨b,mem_univ _,rfl⟩,⟨z,mem_univ _,rfl⟩,?_⟩
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
      exact e (Adj.new.inj he).1.symm

variable {n l : ℕ} {cw : CWComplex (univ : Set Y)}

private def oldChart (f : I → S k → Y) (i : cw.cell l) :
    PartialEquiv (Fin l → ℝ) (Adj f) where
  source := (cw.map l i).source
  target := old '' (cw.map l i).target
  toFun x := old (cw.map l i x)
  invFun
    | old y => (cw.map l i).symm y
    | new _ _ => 0
  map_source' := fun _ hx => ⟨_,(cw.map l i).map_source hx,rfl⟩
  map_target' := by
    rintro _ ⟨y,hy,rfl⟩
    exact (cw.map l i).map_target hy
  left_inv' := fun _ hx => (cw.map l i).left_inv hx
  right_inv' := by
    rintro _ ⟨y,hy,rfl⟩
    exact congrArg old ((cw.map l i).right_inv hy)

private theorem oldChart_cont (hf : ∀ i, Continuous (f i)) (i : cw.cell l) :
    ContinuousOn (oldChart (cw := cw) f i).symm (oldChart (cw := cw) f i).target := by
  let V : Set (Adj f) := old '' (cw.map l i).target
  let q : Adj f → Y
    | old y => y
    | new _ _ => cw.map l i 0
  have cq : ContinuousOn q V := by
    apply (embed_old hf).isEmbedding.continuousOn_iff.mpr
    apply continuousOn_id.congr
    rintro _ ⟨y,_,rfl⟩
    rfl
  have hq : MapsTo q V (cw.map l i).target := by
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  apply ((cw.continuousOn_symm l i).comp cq hq).congr
  rintro _ ⟨y,_,rfl⟩
  rfl

open scoped Classical in
private def pad (x : Fin k → ℝ) : D k :=
  if h : x ∈ closedBall 0 1 then ⟨x,h⟩ else ⟨0,mem_closedBall_self zero_le_one⟩

private theorem pad_eq {x : Fin k → ℝ} (hx : x ∈ closedBall 0 1) :
    pad x = (⟨x,hx⟩ : D k) := by rw [pad,dite_eq_left hx]

private def newChart (f : I → S k → Y) (i : I) :
    PartialEquiv (Fin k → ℝ) (Adj f) where
  source := ball 0 1
  target := range (new i)
  toFun x := disk f i (pad x)
  invFun
    | old _ => 0
    | new _ x => x.val
  map_source' := by
    intro x hx
    refine ⟨⟨x,hx⟩,?_⟩
    rw [pad_eq (ball_subset_closedBall hx)]
    exact (disk_b i ⟨x,hx⟩).symm
  map_target' := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  left_inv' := by
    intro x hx
    erw [pad_eq (ball_subset_closedBall hx), disk_b i (⟨x,hx⟩ : B k)]
  right_inv' := by
    rintro _ ⟨x,rfl⟩
    change disk f i (pad x.val) = new i x
    rw [pad_eq (ball_subset_closedBall x.property)]
    exact disk_b i x

omit [TopologicalSpace Y] in
private theorem newChart_eq (i : I) (x : D k) : newChart f i x = disk f i x := by
  change disk f i (pad x.val) = _
  rw [pad_eq x.property]

omit [TopologicalSpace Y] in
private theorem newChart_b (i : I) (x : B k) : newChart f i x = new i x :=
  (newChart_eq i (bi x)).trans (disk_b i x)

omit [TopologicalSpace Y] in
private theorem newChart_s (i : I) (x : S k) : newChart f i x = old (f i x) :=
  (newChart_eq i (si x)).trans (disk_s i x)

private theorem newChart_cont (i : I) :
    ContinuousOn (newChart f i).symm (newChart f i).target := by
  let q : Adj f → B k
    | old _ => ⟨0,mem_ball_self zero_lt_one⟩
    | new _ x => x
  have cq : ContinuousOn q (range (new i)) := by
    apply (embed_new (f := f) i).isEmbedding.continuousOn_iff.mpr
    apply continuousOn_id.congr
    rintro _ ⟨x,rfl⟩
    rfl
  apply (continuous_subtypeVal.comp_continuousOn cq).congr
  rintro _ ⟨x,rfl⟩
  rfl

private inductive Cell (cw : CWComplex (univ : Set Y)) (k : ℕ) (I : Type) : ℕ → Type
  | base {l : ℕ} (i : cw.cell l) : Cell cw k I l
  | add (i : I) : Cell cw k I k

private def chart (f : I → S k → Y) : ∀ l, Cell cw k I l → PartialEquiv (Fin l → ℝ) (Adj f)
  | _, .base i => oldChart (cw := cw) f i
  | _, .add i => newChart f i

private theorem old_eq (i : cw.cell l) (x : Fin l → ℝ) :
    chart (cw := cw) f l (.base i) x = old (cw.map l i x) := rfl

private theorem add_eq (i : I) (x : D k) :
    chart (cw := cw) f k (.add i) x = disk f i x := newChart_eq i x

private theorem disjoint_charts (f : I → S k → Y) (cw : CWComplex (univ : Set Y)) :
    (univ : Set (Σ l, Cell cw k I l)).PairwiseDisjoint
      (fun a => chart (cw := cw) f a.1 a.2 '' ball 0 1) := by
  rintro ⟨l,i⟩ _ ⟨s,j⟩ _ ne
  apply Set.disjoint_left.mpr
  intro p hp hp'
  cases i with
  | base i =>
    cases j with
    | base j =>
      obtain ⟨x,hx,e⟩ := hp
      obtain ⟨z,hz,d⟩ := hp'
      have e' : cw.map l i x = cw.map s j z := Adj.old.inj (e.trans d.symm)
      have h : (⟨l,i⟩ : Σ l, cw.cell l) ≠ ⟨s,j⟩ := by
        intro he
        exact ne (congrArg (fun a : Σ l,cw.cell l =>
          (⟨a.1,Cell.base a.2⟩ : Σ l,Cell cw k I l)) he)
      exact Set.disjoint_left.mp (cw.pairwiseDisjoint' (mem_univ _) (mem_univ _) h)
        ⟨_,hx,e'⟩ ⟨_,hz,rfl⟩
    | add j =>
      obtain ⟨x,hx,rfl⟩ := hp
      obtain ⟨z,hz,e⟩ := hp'
      have ee := (newChart_b (f := f) j ⟨z,hz⟩).symm.trans
        (show newChart f j z = old (cw.map l i x) from e)
      cases ee
  | add i =>
    cases j with
    | base j =>
      obtain ⟨z,hz,rfl⟩ := hp'
      obtain ⟨x,hx,e⟩ := hp
      have ee := (newChart_b (f := f) i ⟨x,hx⟩).symm.trans
        (show newChart f i x = old (cw.map s j z) from e)
      cases ee
    | add j =>
      obtain ⟨x,hx,e⟩ := hp
      obtain ⟨z,hz,d⟩ := hp'
      have ee := (newChart_b (f := f) i ⟨x,hx⟩).symm.trans
        ((show newChart f i x = newChart f j z from e.trans d.symm).trans
          (newChart_b j ⟨z,hz⟩))
      have h := (Adj.new.inj ee).1
      subst j
      exact ne rfl

private theorem attaching_finite [T2Space Y] (hf : ∀ i, Continuous (f i))
    (hd : ∀ l ≥ k, IsEmpty (cw.cell l)) (l : ℕ) (a : Cell cw k I l) :
    ∃ J : ∀ s, Finset (Cell cw k I s), MapsTo (chart f l a) (sphere 0 1)
      (⋃ s < l, ⋃ j ∈ J s, chart f s j '' closedBall 0 1) := by
  classical
  cases a with
  | base i =>
    obtain ⟨J,hJ⟩ := cw.mapsTo' l i
    refine ⟨fun s => (J s).image Cell.base,?_⟩
    intro x hx
    specialize hJ hx
    simp only [mem_iUnion,exists_prop] at hJ ⊢
    obtain ⟨s,hs,j,hj,z,hz,ez⟩ := hJ
    exact ⟨s,hs,.base j,Finset.mem_image_of_mem _ hj,z,hz,congrArg old ez⟩
  | add i =>
    have hc := Lowering.compact_cells (cw := cw) (isCompact_range (hf i))
    let J (s : ℕ) := (hc.preimage (sigma_mk_injective (i := s)).injOn).toFinset
    refine ⟨fun s => (J s).image Cell.base,?_⟩
    intro x hx
    let b : S k := ⟨x,hx⟩
    have h := (Set.ext_iff.mp (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set Y)))
      (f i b)).mpr (mem_univ _)
    obtain ⟨s,j,hj⟩ := mem_iUnion₂.mp h
    have hmem : j ∈ J s := by
      unfold J
      rw [Set.Finite.mem_toFinset]
      exact ⟨_,mem_range_self b,hj⟩
    have lt : s < k := lt_of_not_ge fun ge => (hd s ge).false j
    obtain ⟨z,hz,e⟩ := hj
    exact mem_iUnion₂.mpr ⟨s,lt,mem_iUnion₂.mpr ⟨.base j,Finset.mem_image_of_mem _ hmem,z,
      ball_subset_closedBall hz,(congrArg old e).trans (newChart_s i b).symm⟩⟩

private theorem closed_weak (cw : CWComplex (univ : Set Y)) (U : Set (Adj f))
    (hU : ∀ l (i : Cell cw k I l), IsClosed (U ∩ chart f l i '' closedBall 0 1)) :
    IsClosed U := by
  rw [closed_test]
  constructor
  · apply cw.closed' _ (subset_univ _)
    intro l i
    have c := (hU l (.base i)).preimage continuous_old
    have e : chart (cw := cw) f l (.base i) '' closedBall 0 1 =
        old '' (cw.map l i '' closedBall 0 1) := by rw [image_image]; rfl
    rw [e,preimage_inter,preimage_image_eq _ (show Injective (old : Y → Adj f)
      from fun _ _ h => Adj.old.inj h)] at c
    exact c
  · intro i
    have c := (hU k (.add i)).preimage (continuous_disk i)
    have e : disk f i ⁻¹' (U ∩ chart (cw := cw) f k (.add i) '' closedBall 0 1) =
        disk f i ⁻¹' U := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.val,x.property,add_eq i x⟩⟩
    rw [e] at c
    exact c

@[instance_reducible]
private def complex [T2Space Y] (cw : CWComplex (univ : Set Y))
    (hf : ∀ i, Continuous (f i)) (hd : ∀ l ≥ k, IsEmpty (cw.cell l)) :
    CWComplex (univ : Set (Adj f)) where
  cell := Cell cw k I
  map := chart f
  source_eq := by
    intro l i
    cases i with
    | base i => exact cw.source_eq _ i
    | add _ => rfl
  continuousOn := by
    intro l i
    cases i with
    | base i => exact continuous_old.comp_continuousOn (cw.continuousOn _ i)
    | add i =>
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (continuous_disk i).congr (fun x => (add_eq i x).symm)
  continuousOn_symm := by
    intro l i
    cases i with
    | base i => exact oldChart_cont (cw := cw) hf i
    | add i => exact newChart_cont i
  pairwiseDisjoint' := disjoint_charts f cw
  mapsTo' := attaching_finite hf hd
  closed' := fun U _ => closed_weak cw U
  union' := by
    apply Set.eq_univ_of_forall
    rintro (y|⟨i,x⟩)
    · obtain ⟨l,i,z,hz,he⟩ := mem_iUnion₂.mp ((Set.ext_iff.mp cw.union' y).mpr (mem_univ _))
      exact mem_iUnion₂.mpr ⟨l,.base i,z,hz,congrArg old he⟩
    · exact mem_iUnion₂.mpr ⟨k,.add i,x.val,ball_subset_closedBall x.property,newChart_b i x⟩

section Action

variable {G : Type} [Group G] {m n : ℕ} {A : Type}
  (X : Stage G m n) (a : A → S (n+1) → X.E)

private def family (p : G × A) (x : S (n+1)) : X.E := X.r p.1 (a p.2 x)

private theorem family_cont (ha : ∀ j, Continuous (a j)) (p : G × A) :
    Continuous (family X a p) := (X.cont _).comp (ha _)

private def move (g : G) : Adj (family X a) → Adj (family X a)
  | old y => old (X.r g y)
  | new p x => new (g*p.1,p.2) x

private theorem move_disk (g : G) (p : G × A) (x : D (n+1)) :
    move X a g (disk (family X a) p x) = disk (family X a) (g*p.1,p.2) x := by
  rcases split_disk x with ⟨b,rfl⟩ | ⟨s,rfl⟩
  · rw [disk_b,disk_b]; rfl
  · rw [disk_s,disk_s]
    change old (X.r g (X.r p.1 (a p.2 s))) = old (X.r (g*p.1) (a p.2 s))
    rw [X.mul]

private theorem move_cell (g : G) (l : ℕ) (i : Cell X.cw (n+1) (G × A) l) :
    ∃ j : Cell X.cw (n+1) (G × A) l, ∀ z ∈ closedBall 0 1,
      move X a g (chart (family X a) l i z) = chart (family X a) l j z := by
  cases i with
  | base i =>
    obtain ⟨j,hj⟩ := X.cells g l i
    exact ⟨.base j,fun z hz => congrArg old (hj z hz)⟩
  | add p =>
    refine ⟨.add (g*p.1,p.2),fun z hz => ?_⟩
    exact (congrArg (move X a g) (add_eq p ⟨z,hz⟩)).trans <|
      (move_disk X a g p ⟨z,hz⟩).trans (add_eq _ ⟨z,hz⟩).symm

private def preserve (l : ℕ) (hl : l ≤ n) :
    X.cw.cell l ≃ Cell X.cw (n+1) (G × A) l := by
  apply Equiv.ofBijective Cell.base
  constructor
  · intro i j h
    exact Cell.base.inj h
  · intro j
    cases j with
    | base i => exact ⟨i,rfl⟩
    | add _ => exact (Nat.not_succ_le_self n hl).elim

private theorem few_cells (hA : n < m → Finite A) (l : ℕ) (hl : l ≤ m) :
    Few (fun i j : Cell X.cw (n+1) (G × A) l => ∃ g, ∀ z ∈ closedBall 0 1,
      move X a g (chart (family X a) l i z) = chart (family X a) l j z) := by
  classical
  by_cases e : l ≤ n
  · obtain ⟨t,u,hu⟩ := X.few l hl
    let e' := preserve (A := A) X l e
    refine ⟨t,fun i => u (e'.symm i),?_⟩
    intro i j he
    obtain ⟨g,hg⟩ := hu _ _ he
    refine ⟨g, fun z hz => ?_⟩
    have eq : move X a g (chart (family X a) l (e' (e'.symm i)) z) =
        chart (family X a) l (e' (e'.symm j)) z := congrArg old (hg z hz)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq
    exact eq
  · have lt := not_le.mp e
    let := hA (lt.trans_le hl)
    let := Fintype.ofFinite A
    let t := Fintype.equivFin A
    let lbl : ∀ d : ℕ, n < d → Cell X.cw (n+1) (G × A) d → A
      | d,hd,.base i => ((X.dim d hd).false i).elim
      | _,_,.add p => p.2
    refine ⟨_,fun i => t (lbl _ lt i),?_⟩
    intro i j h
    cases i with
    | base i => exact ((X.dim _ lt).false i).elim
    | add p =>
      cases j with
      | base j => exact ((X.dim _ lt).false j).elim
      | add q =>
        have eq : p.2 = q.2 := t.injective h
        let g := q.1 * p.1⁻¹
        have he : (g*p.1,p.2) = q := Prod.ext (by simp [g]) eq
        refine ⟨g,fun z hz => ?_⟩
        have hm := move_disk X a g p ⟨z,hz⟩
        rw [he] at hm
        exact (congrArg (move X a g) (add_eq p ⟨z,hz⟩)).trans <|
          hm.trans (add_eq q ⟨z,hz⟩).symm

private def stage (hA : n < m → Finite A) (ha : ∀ i, Continuous (a i)) :
    Stage G m (n+1) where
  E := Adj (family X a)
  top := inferInstance
  t2 := hausdorff (family_cont X a ha)
  cw := complex X.cw (family_cont X a ha) (fun l h => X.dim l h)
  r := move X a
  one := by
    rintro (y|⟨⟨g,i⟩,x⟩)
    · exact congrArg old (X.one y)
    · simp [move]
  mul := by
    rintro g h (y|⟨⟨t,i⟩,x⟩)
    · exact congrArg old (X.mul g h y)
    · simp [move,mul_assoc]
  cont g := continuous_out (continuous_old.comp (X.cont g)) (fun p =>
    (continuous_disk _).congr (fun x => (move_disk X a g p x).symm))
  free := by
    rintro g (y|⟨p,x⟩) h
    · exact X.free g y (Adj.old.inj h)
    · exact mul_eq_right.mp (congrArg Prod.fst (Adj.new.inj h).1)
  cells := move_cell X a
  few := few_cells X a hA
  dim := by
    intro l hl
    constructor
    intro (i : Cell X.cw (n+1) (G × A) l)
    cases i with
    | base i => exact (X.dim l (Nat.lt_trans (Nat.lt_succ_self _) hl)).false i
    | add _ => exact (lt_irrefl _ hl)
  ne := X.ne.map old

private def step (hA : n < m → Finite A) (ha : ∀ i, Continuous (a i)) :
    X.Step (stage X a hA ha) where
  incl := old
  emb := embed_old (family_cont X a ha)
  equiv _ _ := rfl
  cells := preserve X
  chart _ _ _ _ _ := rfl
  extend := extend_real (family_cont X a ha)

end Action
end
end Schesler.Attachment

namespace Schesler.Stage
open Attachment

/-- Freely attach a family of orbits of (n+1)-cells to an n-dimensional
stage. The orbit indices need be finite only below the finiteness cutoff. -/
theorem attach {G : Type} [Group G] {m n : ℕ} (X : Stage G m n) (A : Type)
    (hA : n < m → Finite A)
    (f : A → ↥(sphere (0 : Fin (n+1) → ℝ) 1) → X.E) (hf : ∀ a, Continuous (f a)) :
    ∃ (Y : Stage G m (n+1)) (i : X.Step Y), ∀ a,
      ∃ u : ↥(closedBall (0 : Fin (n+1) → ℝ) 1) → Y.E, Continuous u ∧
        ∀ x : ↥(sphere (0 : Fin (n+1) → ℝ) 1),
          u ⟨x.val,sphere_subset_closedBall x.property⟩ = i.incl (f a x) := by
  refine ⟨stage X f hA hf,Attachment.step X f hA hf,fun a =>
    ⟨disk (family X f) (1,a),continuous_disk _,fun x => ?_⟩⟩
  exact (disk_s (1,a) x).trans (congrArg Adj.old (X.one (f a x)))

end Schesler.Stage
