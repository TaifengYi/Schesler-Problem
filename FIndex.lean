/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import AttachCells
public import StageUnion
public import StageBase
public import UnionData
public import ActionCriterion
public import FiniteAttach
public import StageConclusion

@[expose] public section


open Topology Set Function Metric

namespace Schesler
noncomputable section

variable {J G : Type} [Group J] [Group G] {m n : ℕ}

theorem TypeF.mono (h : TypeF G m) (hle : n ≤ m) : TypeF G n := by
  obtain ⟨E,t,t2,c,cw,fin,π,cov⟩ := h
  exact ⟨E,t,t2,c,cw,fun k hk => fin k (hk.trans hle),π,cov⟩

namespace Stage

/-- Before dimension m, every existing cell dimension has finite
orbit count. Missing dimensions require no colours. -/
theorem finite_action (X : Stage G m n) (hn : n ≤ m) :
    FiniteCellAction G X.cw X.r := by
  refine ⟨X.one,X.mul,X.cont,X.free,
    proper_of_free_cells X.cw X.r X.one X.mul X.cont X.free X.cells,X.cells,?_⟩
  intro k
  by_cases hk : k ≤ n
  · exact X.few k (hk.trans hn)
  · exact ⟨1,fun _ => 0,fun i _ _ => ((X.dim k (not_le.mp hk)).false i).elim⟩

variable {X : Stage G m n} {Y : Stage G m (n+1)}
attribute [local instance] Schesler.Stage.cw

/-- The inclusion of a stage contains the entire lower skeleton of
its one-stage enlargement. -/
theorem Step.contains_lower (i : X.Step Y) :
    (CWComplex.skeletonLT (univ : Set Y.E) ((n+1 : ℕ) : ℕ∞) : Set Y.E) ⊆ range i.incl := by
  intro y hy
  obtain ⟨k,hk,j,z,hz,eq⟩ := CWComplex.mem_skeletonLT_iff.mp hy
  have h : k ≤ n := Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hk)
  obtain ⟨a,rfl⟩ := (i.cells k h).surjective j
  exact ⟨_,(i.chart k h a z (ball_subset_closedBall hz)).trans eq⟩

/-- A sphere in the enlarged complex first deforms into the old stage.
A nullhomotopy there, allowed to use all new cells, finishes the filling. -/
theorem Step.good (i : X.Step Y) (h : Fills (n+1) (range i.incl) univ) : Y.Good := by
  intro k hk f cf _
  have hs (x) : f x ∈ CWComplex.skeleton (univ : Set Y.E) ((n+1 : ℕ) : ℕ∞) := by
    have hy := (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set Y.E))).symm ▸ mem_univ (f x)
    obtain ⟨l,j,hj⟩ := mem_iUnion₂.mp hy
    have hl : l ≤ n+1 := le_of_not_gt (fun he => (Y.dim l he).false j)
    exact CWComplex.mem_skeleton_iff.mpr ⟨l,ENat.natCast_le_natCast.mpr hl,j,hj⟩
  obtain ⟨H,cH,h0,h1,_,_⟩ := Lowering.lower Y.cw hk cf hs
  let g : Lowering.Sph k → Y.E := fun x => H (1,x)
  have cg : Continuous g := cH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,V,cV,v0,v1,_⟩ := h k hk g cg (fun x => i.contains_lower (h1 x))
  let u : (⟨f,cf⟩ : C(Lowering.Sph k,Y.E)).Homotopy ⟨g,cg⟩ :=
    ⟨⟨H,cH⟩,h0,fun _ => rfl⟩
  let v : (⟨g,cg⟩ : C(Lowering.Sph k,Y.E)).Homotopy (ContinuousMap.const _ y) :=
    ⟨⟨V,cV⟩,v0,v1⟩
  exact ⟨y,u.trans v,(u.trans v).continuous,(u.trans v).apply_zero,
    (u.trans v).apply_one,fun _ => mem_univ _⟩

/-- After the desired finiteness degree, attach a disk for every
continuous top-dimensional sphere. Lower-dimensional spheres already
fill by goodness of the preceding stage. -/
theorem Step.fills_all (i : X.Step Y) (hX : X.Good)
    (h : ∀ a : C(Prism.Rim (n+1),X.E), ∃ u : Prism.Disk (n+1) → Y.E,
      Continuous u ∧ ∀ x, u (Prism.inc x) = i.incl (a x)) :
    Fills (n+1) (range i.incl) univ := by
  intro k hk f cf hf
  choose a ha using hf
  have ca : Continuous a := i.emb.toIsEmbedding.continuous_iff.mpr
    (show Continuous (i.incl ∘ a) by rwa [show i.incl ∘ a = f from funext ha])
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with e|lt
  · subst k
    obtain ⟨u,cu,hu⟩ := h ⟨a,ca⟩
    let rad (t : unitInterval × Prism.Rim (n+1)) : Prism.Disk (n+1) :=
      ⟨(1 - t.1.val) • t.2.val,by
        apply mem_closedBall_zero_iff.mpr
        rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.1.property.2),
          mem_sphere_zero_iff_norm.mp t.2.property,mul_one]
        exact sub_le_self _ t.1.property.1⟩
    have cr : Continuous rad :=
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
    let zero : Prism.Disk (n+1) := ⟨0,mem_closedBall_self zero_le_one⟩
    refine ⟨u zero,u ∘ rad,cu.comp cr,?_,?_,fun _ => mem_univ _⟩
    · intro x
      have ex : rad (0,x) = Prism.inc x := Subtype.ext (by
        change (1 - (0 : ℝ)) • x.val = x.val
        rw [sub_zero,one_smul])
      exact (congrArg u ex).trans ((hu x).trans (ha x))
    · intro x
      exact congrArg u (show rad (1,x) = zero from Subtype.ext (by
        change (1 - (1 : ℝ)) • x.val = 0
        rw [sub_self,zero_smul]))
  · obtain ⟨y,H,cH,h0,h1,_⟩ := hX k lt a ca (fun _ => mem_univ _)
    exact ⟨i.incl y,i.incl ∘ H,i.emb.continuous.comp cH,
      fun x => (congrArg i.incl (h0 x)).trans (ha x),
      fun x => congrArg i.incl (h1 x),fun _ => mem_univ _⟩


/-- A finite family of spheres in X with the following property.
In every one-step enlargement where these spheres bound disks, every
sphere of dimension at most n in X becomes nullhomotopic. -/
def FiniteTest (X : Stage G m n) : Prop :=
  ∃ (A : Type) (_ : Finite A) (f : A → Prism.Rim (n+1) → X.E), (∀ a, Continuous (f a)) ∧
    ∀ (Y : Stage G m (n+1)) (i : X.Step Y),
      (∀ a, ∃ u : Prism.Disk (n+1) → Y.E, Continuous u ∧
        ∀ x, u (Prism.inc x) = i.incl (f a x)) → Fills (n+1) (range i.incl) univ

/-- The finite attaching-map criterion through degree m. -/
def FiniteAttachments (G : Type) [Group G] (m : ℕ) : Prop :=
  ∀ n, n < m → ∀ X : Stage G m n, X.Good → X.FiniteTest

theorem finiteTest_of_index (ι : J →* G) (hinj : Injective ι) (hi : ι.range.index ≠ 0)
    (hj : TypeF J (n+1)) (hn : n ≤ m) (hX : X.Good) : X.FiniteTest := by
  obtain ⟨A,hA,f,hf,fill⟩ :=
    finite_attach ι hinj hi hj (X.finite_action hn) X.dim X.ne hX
  exact ⟨A,hA,f,hf,fun Y i => fill Y.E Y.r Y.cont i.incl i.emb.continuous i.emb i.equiv⟩

theorem finiteAttachments_of_index (ι : J →* G) (hinj : Injective ι)
    (hi : ι.range.index ≠ 0) (hj : TypeF J m) : FiniteAttachments G m :=
  fun _ hn _ hX => finiteTest_of_index ι hinj hi (hj.mono hn) hn.le hX

private theorem idIndex (G : Type) [Group G] : (MonoidHom.id G).range.index ≠ 0 := by
  rw [MonoidHom.range_eq_top.mpr (fun x => ⟨x,rfl⟩),Subgroup.index_top]
  exact one_ne_zero

theorem finiteTest_of_typeF (h : TypeF G (n+1)) (hn : n ≤ m) (hX : X.Good) : X.FiniteTest :=
  finiteTest_of_index (MonoidHom.id G) injective_id (idIndex G) h hn hX

theorem finiteAttachments_of_typeF (h : TypeF G m) : FiniteAttachments G m :=
  finiteAttachments_of_index (MonoidHom.id G) injective_id (idIndex G) h

/-- Through degree m use the finite test maps. Above m attach one orbit
of disks for every continuous sphere map. -/
private theorem grow (a : FiniteAttachments G m) (X : Stage G m n) (hX : X.Good) :
    ∃ Y : Stage G m (n+1), Y.Good ∧ Nonempty (X.Step Y) := by
  by_cases hn : n < m
  · obtain ⟨A,hA,f,hf,h⟩ := a n hn X hX
    obtain ⟨Y,i,fill⟩ := attach X A (fun _ => hA) f hf
    exact ⟨Y,i.good (h Y i fill),⟨i⟩⟩
  · obtain ⟨Y,i,fill⟩ := attach X C(Prism.Rim (n+1),X.E) (fun h => (hn h).elim)
      (fun f => f) (fun f => f.continuous)
    exact ⟨Y,i.good (i.fills_all hX fill),⟨i⟩⟩

/-- Build an infinite tower of compatible stages. Compactness puts a
sphere in a finite stage, and the resulting union is contractible. -/
theorem typeF_of_finite_attach (h : FiniteAttachments G m) : TypeF G m := by
  classical
  let T (k : ℕ) := {Z : Stage G m k // Z.Good}
  have ex (k : ℕ) (Z : T k) : ∃ W : T (k+1), Nonempty (Z.val.Step W.val) := by
    obtain ⟨W,hW,e⟩ := grow h Z.val Z.property
    exact ⟨⟨W,hW⟩,e⟩
  choose nxt hnxt using ex
  obtain ⟨Z,hZ⟩ := base G m
  let tower : ∀ k, T k := Nat.rec (motive:=T) ⟨Z,hZ⟩ nxt
  let U (k : ℕ) := (tower k).val
  have step (k : ℕ) : Nonempty ((U k).Step (U (k+1))) := hnxt k (tower k)
  obtain ⟨u⟩ := toUnion U (fun k => Classical.choice (step k))
  exact typeF_of_union U (fun k => (tower k).property) u

theorem typeF_iff_finite_attach : TypeF G m ↔ FiniteAttachments G m :=
  ⟨finiteAttachments_of_typeF,typeF_of_finite_attach⟩

/-- Given type Fₘ, only the top-dimensional finite tests remain to
establish type Fₘ₊₁. No assumption on any higher cells is needed. -/
theorem typeF_succ_iff (h : TypeF G m) :
    TypeF G (m+1) ↔ ∀ X : Stage G (m+1) m, X.Good → X.FiniteTest := by
  refine ⟨fun hs _ hx => finiteTest_of_typeF hs (Nat.le_succ m) hx,fun top =>
    typeF_of_finite_attach ?_⟩
  intro n hn X hx
  rcases (Nat.le_of_lt_succ hn).eq_or_lt with e|lt
  · subst n
    exact top X hx
  · exact finiteTest_of_typeF (h.mono lt) hn.le hx


end Stage

/-- Every group has a classifying space with finite zero-skeleton. -/
theorem typeF_zero (G : Type) [Group G] : TypeF G 0 :=
  Stage.typeF_of_finite_attach fun n hn => (Nat.not_lt_zero n hn).elim

/-- Geometric finiteness ascends from every subgroup of finite index.
The statement is exactly the original hypothesis for the extension. -/
theorem f_index : Circle.FIndexInput :=
  fun _ _ _ _ ι hinj hi _ h =>
    Stage.typeF_of_finite_attach (Stage.finiteAttachments_of_index ι hinj hi h)

/-- Geometric type Fₘ is invariant under finite-index inclusions. -/
theorem typeF_finite_index (ι : J →* G) (hinj : Injective ι) (hi : ι.range.index ≠ 0) :
    TypeF J m ↔ TypeF G m :=
  ⟨f_index J G ι hinj hi m,fun h => h.restrict ι hinj hi⟩

end
end Schesler
