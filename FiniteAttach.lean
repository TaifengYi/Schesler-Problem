/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import AttachExtend

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler
noncomputable section

namespace Prism

variable {n : ℕ} {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]

/-- The projected prism extends the projected boundary paths as soon as the
single projected sphere map extends over its disk. -/
theorem paths_post (a b : Disk n → Y) (f : Rim n → C(unitInterval, Y))
    (F : Rim (n+1) → Y)
    (h0 : ∀ x : Rim (n+1), time (inc x) = 0 → F x = a (base (inc x)))
    (h1 : ∀ x : Rim (n+1), time (inc x) = 1 → F x = b (base (inc x)))
    (hs : ∀ (x : Rim (n+1)) (h : (base (inc x)).val ∈ sphere (0 : Fin n → ℝ) 1),
        F x = f ⟨(base (inc x)).val, h⟩ (time (inc x)))
    (j : Y → W) (U : Disk (n+1) → W) (cU : Continuous U)
    (hU : ∀ x : Rim (n+1), U (inc x) = j (F x)) :
    ∃ u : Disk n → C(unitInterval, W), Continuous u ∧
      (∀ x t, u (inc x) t = j (f x t)) ∧ ∀ x, u x 0 = j (a x) ∧ u x 1 = j (b x) := by
  let u : C(Disk n × unitInterval, W) := ⟨U ∘ pack, cU.comp continuous_pack⟩
  have eq (p : Disk n × unitInterval)
      (h : (pack p).val ∈ sphere (0 : Fin (n+1) → ℝ) 1) :
      u p = j (F ⟨(pack p).val,h⟩) := hU ⟨(pack p).val,h⟩
  refine ⟨u.curry,u.curry.continuous,?_,fun x => ⟨?_,?_⟩⟩
  · intro x t
    let p : Disk n × unitInterval := (inc x,t)
    let y : Rim (n+1) := ⟨(pack p).val,pack_side x t⟩
    have ed : base (inc y) = inc x := base_pack p
    have et : time (inc y) = t := time_pack p
    have hm : (base (inc y)).val ∈ sphere (0 : Fin n → ℝ) 1 := ed.symm ▸ x.property
    have ex : (⟨(base (inc y)).val,hm⟩ : Rim n) = x :=
      Subtype.ext (congrArg (fun d : Disk n => d.val) ed)
    exact (eq p y.property).trans (congrArg j ((hs y hm).trans (by rw [ex,et])))
  · let p : Disk n × unitInterval := (x,0)
    let y : Rim (n+1) := ⟨(pack p).val,pack_cap x 0 (Or.inl rfl)⟩
    exact (eq p y.property).trans (congrArg j ((h0 y (time_pack p)).trans (congrArg a (base_pack p))))
  · let p : Disk n × unitInterval := (x,1)
    let y : Rim (n+1) := ⟨(pack p).val,pack_cap x 1 (Or.inr rfl)⟩
    exact (eq p y.property).trans (congrArg j ((h1 y (time_pack p)).trans (congrArg b (base_pack p))))

end Prism

variable {J G Y Z : Type} [Group J] [Group G] [TopologicalSpace Y] [T2Space Y]
    {cw : CWComplex (univ : Set Y)} {r : G → Y → Y} {n : ℕ}

/-- A homotopy of two equivariant maps over the lower skeleton has finitely
many remaining obstruction spheres up to translation. Filling just their
images in W suffices for a homotopy of the two composites on all of Y. -/
theorem finite_prisms (hr : FiniteCellAction G cw r) (hd : ∀ k > n, IsEmpty (cw.cell k))
    (hne : Nonempty Y) (hf : Fills n (univ : Set Y) univ)
    (a : Y → Y) (ca : Continuous a) (ea : ∀ g y, a (r g y) = r g (a y)) :
    ∃ (A : Type) (_ : Finite A) (f : A → Prism.Rim (n+1) → Y), (∀ x, Continuous (f x)) ∧
      ∀ (W : Type) [TopologicalSpace W] (s : G → W → W), (∀ g, Continuous (s g)) →
      ∀ i : Y → W, Continuous i → (∀ g x, i (r g x) = s g (i x)) →
      (∀ x, ∃ u : Prism.Disk (n+1) → W, Continuous u ∧
        ∀ y : Prism.Rim (n+1), u (Prism.inc y) = i (f x y)) →
      ∃ P : Y → C(unitInterval,W), Continuous P ∧ ∀ y, P y 0 = i y ∧ P y 1 = i (a y) := by
  obtain ⟨H,cH,eH,hH⟩ := cell_homotopy hr hr.1 hr.2.1 hr.2.2.1 hne hf
    continuous_id ca (fun _ _ => rfl) ea
  let d (j : cw.cell n) (x : Prism.Disk n) := cw.map n j x
  have cd (j) : Continuous (d j) := (cw.continuousOn n j).domRestrict
  let e (j) := d j ∘ Prism.inc
  have ce (j) : Continuous (e j) := (cd j).comp Prism.continuous_inc
  have low (j) (x) : e j x ∈ skeletonLT (univ : Set Y) (n : ℕ∞) :=
    CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set Y)) n j ⟨x.val,x.property,rfl⟩
  obtain ⟨A,inst,rep,c,hrep⟩ := orbitReps (hr.2.2.2.2.2.2 n)
  choose g hg using hrep
  choose f cf h0 h1 hs using fun x : A =>
    Prism.boundary (d (rep x)) (a ∘ d (rep x)) (cd _) (ca.comp (cd _))
      (H ∘ e (rep x)) (cH.comp_continuous (ce _) (low _)) (fun t => hH _ (low _ t))
  refine ⟨A,inst,f,cf,?_⟩
  intro W _ s cs i ci ei fill
  choose U cU hU using fill
  choose u cu es eu using fun x : A =>
    Prism.paths_post (d (rep x)) (a ∘ d (rep x)) (H ∘ e (rep x)) (f x)
      (h0 x) (h1 x) (hs x) i (U x) (cU x) (hU x)
  let I : C(Y,W) := ⟨i,ci⟩
  let S (j : cw.cell n) : C(W,W) := ⟨s (g j),cs (g j)⟩
  let v (j : cw.cell n) (x : Prism.Disk n) := (S j).comp (u (c j) x)
  have cv (j) : Continuous (v j) := (ContinuousMap.continuous_postcomp (S j)).comp (cu _)
  have ecell (j) (x : Prism.Disk n) : r (g j) (d (rep (c j)) x) = d j x := hg j x x.property
  have edge (j) (x : Prism.Rim n) : r (g j) (e (rep (c j)) x) = e j x :=
    ecell j (Prism.inc x)
  have hv (j) (x : Prism.Rim n) : v j (Prism.inc x) = I.comp (H (cw.map n j x)) := by
    ext t
    change s (g j) (u (c j) (Prism.inc x) t) = i (H (e j x) t)
    rw [es,comp_apply,← ei,← edge j x,eH _ _ (low _ x)]
  obtain ⟨P,cP,hP,hv'⟩ := extend_top hd
    ((ContinuousMap.continuous_postcomp I).comp_continuousOn cH) cv hv
  refine ⟨P,cP,fun y => ?_⟩
  have hy : y ∈ (univ : Set Y) := mem_univ _
  rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set Y))] at hy
  obtain ⟨k,j,x,hx,rfl⟩ := mem_iUnion₂.mp hy
  have hk : k ≤ n := le_of_not_gt fun h => (hd k h).false j
  rcases hk.eq_or_lt with e'|h
  · subst k
    let b : Prism.Disk n := ⟨x,ball_subset_closedBall hx⟩
    change P (d j b) 0 = i (d j b) ∧ P (d j b) 1 = i (a (d j b))
    have eq : P (d j b) = v j b := hv' j b
    rw [eq]
    change s (g j) (u (c j) b 0) = i (d j b) ∧ s (g j) (u (c j) b 1) = i (a (d j b))
    rw [(eu (c j) b).1,(eu (c j) b).2,comp_apply,← ei,← ei,← ea,ecell]
    exact ⟨rfl,rfl⟩
  · have h' : cw.map k j x ∈ skeletonLT (univ : Set Y) (n : ℕ∞) :=
      CWComplex.mem_skeletonLT_iff.mpr ⟨k,ENat.natCast_lt_natCast.mpr h,j,x,hx,rfl⟩
    change P (cw.map k j x) 0 = i (cw.map k j x) ∧ P (cw.map k j x) 1 = i (a (cw.map k j x))
    rw [hP h']
    exact ⟨congrArg i (hH _ h').1,congrArg i (hH _ h').2⟩

/-- A comparison map into a higher-dimensional complex can be chosen with
image in the source-dimensional skeleton. The disk approximation fixes the
already constructed boundaries. -/
theorem compare_to_skeleton [TopologicalSpace Z] [T2Space Z]
    {d : CWComplex (univ : Set Z)} {s : G → Z → Z}
    (hr : FiniteCellAction G cw r) (hd : ∀ k > n, IsEmpty (cw.cell k))
    (hs : FiniteCellAction G d s) (nz : Nonempty Z) (fz : Fills (n+1) (univ : Set Z) univ) :
    ∃ a : Y → Z, Continuous a ∧ (∀ g y, a (r g y) = s g (a y)) ∧
      ∀ y, a y ∈ skeletonLT (univ : Set Z) ((n+1 : ℕ) : ℕ∞) := by
  let P (_ : Y) (z : Z) := z ∈ skeletonLT (univ : Set Z) ((n+1 : ℕ) : ℕ∞)
  have ex := cell_section (m := n+1) hr hs.1 hs.2.1 hs.2.2.1 nz P
    (fun g _ _ h => cell_action_maps_skeleton hs g (n+1) h) (fun k hk _ f cf ef => by
      obtain ⟨u,cu,eu⟩ := fills_disk nz fz hk.le f cf
      obtain ⟨g,cg,hg,eg⟩ := Lowering.relative_disk d (Nat.lt_succ_iff.mp hk) cu
      refine ⟨g,cg,fun x => ?_,fun x => ?_⟩
      · refine (eg _ ?_).trans (eu x)
        rw [eu]
        have he := ef x
        unfold P at he
        rw [Nat.cast_succ] at he
        exact he
      · unfold P
        rw [Nat.cast_succ]
        exact hg x)
  obtain ⟨a,ca,ea,ha⟩ := ex
  rw [skeletonLT_top_of_dim hd] at ca
  have h (y : Y) : y ∈ skeletonLT (univ : Set Y) ((n+1 : ℕ) : ℕ∞) := by
    change y ∈ (skeletonLT (univ : Set Y) ((n+1 : ℕ) : ℕ∞) : Set Y)
    rw [skeletonLT_top_of_dim hd]
    exact mem_univ y
  exact ⟨a,continuousOn_univ.mp ca,fun g y => ea g y (h y),fun y => ha y (h y)⟩

omit [T2Space Y] in
/-- Factoring a map up to homotopy through an n-connected space kills all
sphere classes through dimension n in the image of an embedding. -/
theorem fills_of_factor [TopologicalSpace Z] {W : Type} [TopologicalSpace W]
    {i : Y → W} (hi : IsEmbedding i) {a : Y → Z} (ca : Continuous a)
    {c : Z → W} (cc : Continuous c) (fz : Fills (n+1) (univ : Set Z) univ)
    (P : Y → C(unitInterval,W)) (cP : Continuous P)
    (hP : ∀ y, P y 0 = i y ∧ P y 1 = c (a y)) :
    Fills (n+1) (range i) univ := by
  intro k hk f cf hf
  choose g hg using hf
  have he : i ∘ g = f := funext hg
  have cg : Continuous g := hi.continuous_iff.mpr (he.symm ▸ cf)
  obtain ⟨z,F,cF,f0,f1,_⟩ := fz k hk (a ∘ g) (ca.comp cg) (fun _ => mem_univ _)
  let X := Prism.Rim (k+1)
  let G : unitInterval × X → W := fun x => P (g x.2) x.1
  have cG : Continuous G := ((cP.comp cg).comp continuous_snd).eval continuous_fst
  obtain ⟨H,cH,h0,h1,_⟩ := join_controlled (h := fun _ => 0) (u := 0) G (c ∘ F)
    cG (cc.comp cF) (fun x => (hP (g x)).2.trans (congrArg c (f0 x).symm))
    (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨c z,H,cH,fun x => (h0 x).trans ((hP (g x)).1.trans (hg x)),
    fun x => (h1 x).trans (congrArg c (f1 x)),fun _ => mem_univ _⟩

/-- Finite-index induction step. Two finite families of spheres suffice:
the attaching spheres of a subgroup model transferred to Y and the boundary
prisms for the comparison homotopy. The target W need not yet be connected. -/
theorem finite_attach_model (ι : J →* G) (hinj : Injective ι) (hi : ι.range.index ≠ 0)
    (hj : FiniteSigmaModel J (n+1)) (hr : FiniteCellAction G cw r)
    (hd : ∀ k > n, IsEmpty (cw.cell k)) (hne : Nonempty Y)
    (hfill : Fills n (univ : Set Y) univ) :
    ∃ (A : Type) (_ : Finite A) (f : A → ↥(sphere (0 : Fin (n+1) → ℝ) 1) → Y),
      (∀ a, Continuous (f a)) ∧ ∀ (W : Type) [TopologicalSpace W] (s : G → W → W),
      (∀ g, Continuous (s g)) → ∀ i : Y → W, Continuous i → IsClosedEmbedding i →
      (∀ g x, i (r g x) = s g (i x)) →
      (∀ a, ∃ u : ↥(closedBall (0 : Fin (n+1) → ℝ) 1) → W, Continuous u ∧
        ∀ x : ↥(sphere (0 : Fin (n+1) → ℝ) 1),
          u ⟨x.val,sphere_subset_closedBall x.property⟩ = i (f a x)) →
      Fills (n+1) (range i) univ := by
  obtain ⟨Z,tZ,t2,d,s,nz,dz,fz,hs⟩ := hj
  have hJ := hr.restrict ι hinj hi
  obtain ⟨a,ca,ea,ha⟩ := compare_to_skeleton hJ hd hs nz fz
  obtain ⟨b,cb,eb,_⟩ := cell_section (m := n+1) hs hJ.1 hJ.2.1 hJ.2.2.1 hne
    (fun _ _ => True) (fun _ _ _ _ => trivial) (fun k hk _ f cf _ => by
      obtain ⟨v,cv,ev⟩ := fills_disk hne hfill (Nat.lt_succ_iff.mp hk) f cf
      exact ⟨v,cv,ev,fun _ => trivial⟩)
  have eba (g : J) (y : Y) : (b ∘ a) (r (ι g) y) = r (ι g) ((b ∘ a) y) :=
    (congrArg b (ea g y)).trans (eb g _ (ha y))
  obtain ⟨A,fa,F,cF,extF⟩ := finite_extend hs dz b cb eb
  obtain ⟨B,fb,H,cH,extH⟩ := finite_prisms hJ hd hne hfill (b ∘ a) (cb.comp_continuous ca ha) eba
  refine ⟨A ⊕ B,inferInstance,Sum.elim F H,?_,?_⟩
  · rintro (x|x)
    · exact cF x
    · exact cH x
  intro W _ t ct i ci hi' ei fill
  obtain ⟨c,cc,ec⟩ := extF W (fun g => t (ι g)) (fun g => ct (ι g)) i ci
    (fun g => ei (ι g)) (fun x => fill (.inl x))
  obtain ⟨P,cP,hP⟩ := extH W (fun g => t (ι g)) (fun g => ct (ι g)) i ci
    (fun g => ei (ι g)) (fun x => fill (.inr x))
  exact fills_of_factor hi'.isEmbedding ca cc fz P cP
    (fun y => ⟨(hP y).1,(hP y).2.trans (ec (ha y)).symm⟩)

theorem finite_attach (ι : J →* G) (hinj : Injective ι) (hi : ι.range.index ≠ 0)
    (hj : TypeF J (n+1)) (hr : FiniteCellAction G cw r)
    (hd : ∀ k > n, IsEmpty (cw.cell k)) (hne : Nonempty Y)
    (hfill : Fills n (univ : Set Y) univ) :
    ∃ (A : Type) (_ : Finite A) (f : A → ↥(sphere (0 : Fin (n+1) → ℝ) 1) → Y),
      (∀ a, Continuous (f a)) ∧ ∀ (W : Type) [TopologicalSpace W] (s : G → W → W),
      (∀ g, Continuous (s g)) → ∀ i : Y → W, Continuous i → IsClosedEmbedding i →
      (∀ g x, i (r g x) = s g (i x)) →
      (∀ a, ∃ u : ↥(closedBall (0 : Fin (n+1) → ℝ) 1) → W, Continuous u ∧
        ∀ x : ↥(sphere (0 : Fin (n+1) → ℝ) 1),
          u ⟨x.val,sphere_subset_closedBall x.property⟩ = i (f a x)) →
      Fills (n+1) (range i) univ :=
  finite_attach_model ι hinj hi hj.finiteSigmaModel hr hd hne hfill

end
end Schesler
