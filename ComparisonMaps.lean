/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import LiftComplex
public import SigmaIndex
public import ActionCriterion

@[expose] public section


open Topology Topology.CWComplex Function Set Metric

namespace Schesler.ChartAction
noncomputable section

variable {E Z G : Type} [Group G] [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Z] {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Z)}
    (A : ChartAction G d) (B : ChartAction G c) {n : ℕ}

theorem maps_skeleton (g : G) (n : ℕ) :
    MapsTo (A.run g) (skeleton (univ : Set E) (n : ℕ∞)) (skeleton (univ : Set E) (n : ℕ∞)) := by
  intro x hx
  obtain ⟨k,hk,i,z,hz,rfl⟩ := CWComplex.mem_skeleton_iff.mp hx
  obtain ⟨j,hj⟩ := A.cellular g k i
  exact CWComplex.mem_skeleton_iff.mpr ⟨k,hk,j,z,hz,(hj z (ball_subset_closedBall hz)).symm⟩

theorem maps_skeletonLT (g : G) (n : ℕ) :
    MapsTo (A.run g) (skeletonLT (univ : Set E) (n : ℕ∞))
      (skeletonLT (univ : Set E) (n : ℕ∞)) := by
  intro x hx
  obtain ⟨k,hk,i,z,hz,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hx
  obtain ⟨j,hj⟩ := A.cellular g k i
  exact CWComplex.mem_skeletonLT_iff.mpr ⟨k,hk,j,z,hz,(hj z (ball_subset_closedBall hz)).symm⟩

def Carries (g : G) (i j : d.cell n) : Prop :=
  ∀ x ∈ closedBall 0 1, A.run g (d.map n i x) = d.map n j x

omit [T2Space E] in
private theorem unique_transport (hf : ∀ g x, A.run g x = x → g = 1)
    {g a : G} {i j : d.cell n} (h : A.Carries g i j) (h' : A.Carries a i j) : g = a := by
  have e : g⁻¹ * a = 1 := by
    apply hf _ (d.map n i 0)
    rw [A.mul,h' _ (mem_closedBall_self zero_le_one), ← h _ (mem_closedBall_self zero_le_one),
      ← A.mul,inv_mul_cancel,A.unit]
  exact inv_mul_eq_one.mp e

omit [T2Space E] in
theorem transport (hf : ∀ g x, A.run g x = x → g = 1) (n : ℕ) :
    ∃ (a : d.cell n → d.cell n) (w : d.cell n → G),
      (∀ i, A.Carries (w i) (a i) i) ∧
      ∀ (g : G) (i j : d.cell n), A.Carries g i j → a j = a i ∧ w j = g * w i := by
  let R (i k : d.cell n) := ∃ g, A.Carries g k i
  have ex (i : d.cell n) : ∃ k, R i k := ⟨i,1,fun _ _ => A.unit _⟩
  let a (i : d.cell n) : d.cell n := Classical.choose (ex i)
  have ha (i : d.cell n) : R i (a i) := Classical.choose_spec (ex i)
  choose w hw using ha
  refine ⟨a,w,hw,?_⟩
  intro g i j hij
  have same : R j = R i := by
    funext k
    apply propext
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨g⁻¹ * b,fun x hx => by
        rw [A.mul,hb x hx,← hij x hx,← A.mul,inv_mul_cancel,A.unit]⟩
    · rintro ⟨b,hb⟩
      exact ⟨g*b,fun x hx => by rw [A.mul,hb x hx,hij x hx]⟩
  have ea : a j = a i := by unfold a; congr 1
  refine ⟨ea,A.unique_transport hf (hw j) ?_⟩
  intro x hx
  rw [ea,A.mul,hw i x hx,hij x hx]

/-- Extend over all cell orbits, without a dimension or orbit bound.
The section on each larger skeleton agrees exactly on all earlier cells. -/
theorem equivariant_section (hf : ∀ g x, A.run g x = x → g = 1)
    (s : G → Z → Z) (hsm : ∀ g h z, s (g*h) z = s g (s h z))
    (hsc : ∀ g, Continuous (s g)) (hz : Nonempty Z) (P : E → Z → Prop)
    (hp : ∀ g y z, P y z → P (A.run g y) (s g z))
    (he : ∀ n (i : d.cell n) (f : Prism.Rim n → Z),
      Continuous f → (∀ x : Prism.Rim n, P (d.map n i x) (f x)) →
      ∃ u : Prism.Disk n → Z, Continuous u ∧ (∀ x, u (Prism.inc x) = f x) ∧
        ∀ x : Prism.Disk n, P (d.map n i x) (u x)) :
    ∃ f : E → Z, Continuous f ∧ (∀ g x, f (A.run g x) = s g (f x)) ∧ ∀ y, P y (f y) := by
  let S (n : ℕ) := (skeletonLT (univ : Set E) (n : ℕ∞) : Set E)
  have am {k n : ℕ} (h : k ≤ n) : S k ⊆ S n :=
    CWComplex.skeletonLT_mono (ENat.natCast_le_natCast.mpr h)
  have low {k n : ℕ} (hk : k < n) (i : d.cell k) (x : Prism.Disk k) :
      d.map k i x ∈ S n :=
    CWComplex.skeletonLT_mono (show (k : ℕ∞) + 1 ≤ n by exact_mod_cast hk)
      (CWComplex.closedCell_subset_skeletonLT (C := (univ : Set E)) k i ⟨x.val,x.property,rfl⟩)
  let T (n : ℕ) := {f : E → Z // ContinuousOn f (S n) ∧ (∀ y ∈ S n, P y (f y)) ∧
    ∀ g y, y ∈ S n → f (A.run g y) = s g (f y)}
  have extend (n : ℕ) (f : T n) : ∃ u : T (n+1), EqOn u.val f.val (S n) := by
    obtain ⟨cf,pf,ef⟩ := f.property
    have fr (i : d.cell n) (x : Prism.Rim n) : d.map n i x ∈ S n :=
      CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set E)) n i ⟨x.val,x.property,rfl⟩
    have ex (i : d.cell n) := he n i (fun x => f.val (d.map n i x))
      (cf.comp_continuous ((d.continuousOn n i).comp_continuous continuous_subtypeVal
        (fun x : Prism.Rim n => sphere_subset_closedBall x.property)) (fr i))
      (fun x => pf _ (fr i x))
    choose u cu eu pu using ex
    obtain ⟨a,w,hw,trans⟩ := A.transport hf n
    let v (i : d.cell n) (x : Prism.Disk n) := s (w i) (u (a i) x)
    have cv (i : d.cell n) : Continuous (v i) := (hsc _).comp (cu _)
    have ev (i : d.cell n) (x : Prism.Rim n) : v i (Prism.inc x) = f.val (d.map n i x) := by
      unfold v
      rw [eu (a i) x,← hw i x (sphere_subset_closedBall x.property),ef _ _ (fr _ _)]
    have pv (i : d.cell n) (x : Prism.Disk n) : P (d.map n i x) (v i x) := by
      rw [← hw i x x.property]
      exact hp _ _ _ (pu _ _)
    obtain ⟨F,hF,hv⟩ := paste_skeleton (cw:=d) f.val v ev
    refine ⟨⟨F,continuousOn_skeletonLT (cw:=d) ?_,?_,?_⟩,hF⟩
    · intro k hk i
      rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with e|lt
      · subst k
        simp_rw [hv i]
        exact cv _
      · have eq (x : Prism.Disk k) := hF (low lt i x)
        simp_rw [eq]
        exact cf.comp_continuous (d.continuousOn k i).domRestrict (low lt i)
    · intro y hy
      obtain ⟨k,hk,i,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
      let b : Prism.Disk k := ⟨x,ball_subset_closedBall hx⟩
      change P (d.map k i b) (F (d.map k i b))
      rcases (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hk)).eq_or_lt with e|lt
      · subst k
        rw [hv i b]
        exact pv i b
      · rw [hF (low lt i b)]
        exact pf _ (low lt i b)
    · intro g y hy
      obtain ⟨k,hk,i,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
      obtain ⟨j,hj⟩ := A.cellular g k i
      let b : Prism.Disk k := ⟨x,ball_subset_closedBall hx⟩
      change F (A.run g (d.map k i b)) = s g (F (d.map k i b))
      rcases (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hk)).eq_or_lt with e|lt
      · subst k
        obtain ⟨ha,hww⟩ := trans g i j hj
        rw [hj _ b.property,hv j b,hv i b]
        unfold v
        rw [ha,hww,hsm]
      · have hy' := low lt i b
        rw [hF (A.maps_skeletonLT g n hy'),hF hy',ef g _ hy']
  have empty (y : E) (hy : y ∈ S 0) : False := by
    obtain ⟨n,hn,_⟩ := CWComplex.mem_skeletonLT_iff.mp hy
    exact (Nat.not_lt_zero _ (ENat.natCast_lt_natCast.mp hn)).elim
  let initial : T 0 := ⟨fun _ => Classical.choice hz, continuousOn_const,
    fun y hy => (empty _ hy).elim,fun _ y hy => (empty y hy).elim⟩
  choose step hstep using extend
  let F : (n : ℕ) → T n := Nat.rec (motive:=T) initial step
  have coh {k n : ℕ} (h : k ≤ n) : EqOn (F n).val (F k).val (S k) := by
    induction h with
    | refl => exact fun _ _ => rfl
    | step h ih => exact fun _ hy => (hstep _ (F _) (am h hy)).trans (ih hy)
  have covers (y : E) : ∃ n, y ∈ S n := by
    have hy := (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set E))).symm ▸ mem_univ y
    obtain ⟨k,i,hi⟩ := mem_iUnion₂.mp hy
    exact ⟨k+1,CWComplex.mem_skeletonLT_iff.mpr
      ⟨k,ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k),i,hi⟩⟩
  choose l hl using covers
  let f (y : E) := (F (l y)).val y
  have glue (k : ℕ) : EqOn f (F k).val (S k) := by
    intro y hy
    rcases le_total k (l y) with h|h
    · exact coh h hy
    · exact (coh h (hl y)).symm
  refine ⟨f,continuous_iff_isClosed.mpr ?_,?_,fun y => (F _).property.2.1 _ (hl y)⟩
  · intro t ht
    apply (CWComplex.closed (univ : Set E) _ (subset_univ _)).mpr
    intro k i
    let b : Prism.Disk k → E := fun x => d.map k i x
    have cb : Continuous b := (d.continuousOn k i).domRestrict
    have rb : range b = closedCell (C := (univ : Set E)) k i := by
      ext y
      exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
    have cf : Continuous (f ∘ b) :=
      ((F (k+1)).property.1.comp_continuous cb (low (Nat.lt_succ_self k) i)).congr
        fun x => (glue _ (low (Nat.lt_succ_self k) i x)).symm
    rw [← rb,← image_preimage_eq_inter_range]
    exact cb.isClosedMap _ (ht.preimage cf)
  · intro g x
    rw [glue _ (A.maps_skeletonLT g _ (hl x)),glue _ (hl x)]
    exact (F _).property.2.2 _ _ (hl x)

private theorem in_skel (i : d.cell n) (x : Prism.Disk n) :
    d.map n i x ∈ skeleton (univ : Set E) (n : ℕ∞) :=
  CWComplex.closedCell_subset_skeleton (C := (univ : Set E)) n i ⟨x.val,x.property,rfl⟩

private theorem rim_of_lower (i : d.cell n) (x : Prism.Disk n) {k : ℕ} (hk : k < n)
    (h : d.map n i x ∈ skeleton (univ : Set E) (k : ℕ∞)) :
    x.val ∈ sphere (0 : Fin n → ℝ) 1 := by
  rw [← closedBall_sdiff_ball]
  refine ⟨x.property,fun hx => ?_⟩
  have hs : (k : ℕ∞) + 1 ≤ (n : ℕ∞) := by exact_mod_cast hk
  exact disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell (C := (univ : Set E))
    (j := i) hs) h ⟨x.val,hx,rfl⟩

variable [T2Space Z] [ContractibleSpace Z]

/-- A free source admits equivariant comparison into a contractible
cellular target. The map preserves each skeleton in all dimensions. -/
theorem compare (hf : ∀ g x, A.run g x = x → g = 1) :
    ∃ p : E → Z, Continuous p ∧ (∀ g x, p (A.run g x) = B.run g (p x)) ∧
      ∀ n : ℕ, MapsTo p (skeleton (univ : Set E) (n : ℕ∞)) (skeleton (univ : Set Z) (n : ℕ∞)) := by
  let P (x : E) (z : Z) := ∀ k : ℕ, x ∈ skeleton (univ : Set E) (k : ℕ∞) →
    z ∈ skeleton (univ : Set Z) (k : ℕ∞)
  have hp (g : G) (x : E) (z : Z) (hx : P x z) : P (A.run g x) (B.run g z) := by
    intro k hk
    have ht := A.maps_skeleton g⁻¹ k hk
    rw [← A.mul,inv_mul_cancel,A.unit] at ht
    exact B.maps_skeleton g k (hx k ht)
  have ex := A.equivariant_section hf B.run B.mul B.cont (by infer_instance) P hp
    (fun n i f cf ef => by
      obtain ⟨u,cu,eu⟩ := fills_disk (by infer_instance) (contractible_fills n) le_rfl f cf
      obtain ⟨v,cv,hv,ev⟩ := Lowering.relative_disk c le_rfl cu
      have eq (x : Prism.Rim n) : v (Prism.inc x) = f x := by
        refine (ev _ ?_).trans (eu x)
        rw [show u (Prism.inc x) = f x from eu x]
        exact ef x n (in_skel (d:=d) i (Prism.inc x))
      refine ⟨v,cv,eq,?_⟩
      intro x k hk
      rcases le_or_gt n k with h|h
      · exact CWComplex.skeleton_mono (ENat.natCast_le_natCast.mpr h) (hv x)
      · let t : Prism.Rim n := ⟨x.val,rim_of_lower (d:=d) i x h hk⟩
        have et : v x = f t := eq t
        rw [et]
        exact ef t k hk)
  obtain ⟨p,cp,ep,h⟩ := ex
  exact ⟨p,cp,ep,fun k y hy => h y k hy⟩

open Prism

/-- Extend a family of paths over a cell, keeping the image in the
next skeleton by relative cellular approximation on the prism. -/
private theorem filtered_paths [ContractibleSpace E] (i : d.cell n)
    (p : E → E) (cp : Continuous p)
    (sp : ∀ k : ℕ, MapsTo p (skeleton (univ : Set E) (k : ℕ∞)) (skeleton (univ : Set E) (k : ℕ∞)))
    (f : Rim n → C(unitInterval,E)) (cf : Continuous f)
    (he : ∀ x, f x 0 = d.map n i x ∧ f x 1 = p (d.map n i x))
    (hs' : ∀ x t, f x t ∈ skeleton (univ : Set E) ((n+1 : ℕ) : ℕ∞)) :
    ∃ v : Disk n → C(unitInterval,E), Continuous v ∧ (∀ x, v (inc x) = f x) ∧
      ∀ x, v x 0 = d.map n i x ∧ v x 1 = p (d.map n i x) ∧
        ∀ t, v x t ∈ skeleton (univ : Set E) ((n+1 : ℕ) : ℕ∞) := by
  let a : Disk n → E := fun x => d.map n i x
  have ca : Continuous a := (d.continuousOn n i).domRestrict
  obtain ⟨F,cF,h0,h1,hs⟩ := boundary a (p ∘ a) ca (cp.comp ca) f cf he
  have low (x : Rim (n+1)) : F x ∈ skeleton (univ : Set E) ((n+1 : ℕ) : ℕ∞) := by
    have sub := CWComplex.skeleton_mono (C := (univ : Set E))
      (ENat.natCast_le_natCast.mpr (Nat.le_succ n))
    rcases rim_cases x with h|h|h
    · rw [hs x h]
      exact hs' _ _
    · rw [h0 x h]
      exact sub (in_skel (d:=d) i _)
    · rw [h1 x h]
      exact sub (sp n (in_skel (d:=d) i _))
  obtain ⟨V,cV,hV⟩ := fills_disk (by infer_instance) (contractible_fills (n+1)) le_rfl F cF
  obtain ⟨U,cU,memU,eU⟩ := Lowering.relative_disk d le_rfl cV
  have hU (x : Rim (n+1)) : U (inc x) = F x := (eU _ ((hV x).symm ▸ low x)).trans (hV x)
  let u : C(Disk n × unitInterval,E) := ⟨U ∘ pack,cU.comp continuous_pack⟩
  have eq (q : Disk n × unitInterval)
      (h : (pack q).val ∈ sphere (0 : Fin (n+1) → ℝ) 1) :
      u q = F ⟨(pack q).val,h⟩ := hU ⟨(pack q).val,h⟩
  refine ⟨u.curry,u.curry.continuous,?_,fun x => ⟨?_,?_,fun t => memU (pack (x,t))⟩⟩
  · intro x
    ext t
    let q : Disk n × unitInterval := (inc x,t)
    let y : Rim (n+1) := ⟨(pack q).val,pack_side x t⟩
    have ed : base (inc y) = inc x := base_pack q
    have et : time (inc y) = t := time_pack q
    have hm : (base (inc y)).val ∈ sphere (0 : Fin n → ℝ) 1 := ed.symm ▸ x.property
    have ex : (⟨(base (inc y)).val,hm⟩ : Rim n) = x := Subtype.ext (congrArg (fun v : Disk n => v.val) ed)
    exact (eq q y.property).trans ((hs y hm).trans (by rw [ex,et]))
  · let q : Disk n × unitInterval := (x,0)
    let y : Rim (n+1) := ⟨(pack q).val,pack_cap x 0 (Or.inl rfl)⟩
    exact (eq q y.property).trans ((h0 y (time_pack q)).trans (congrArg a (base_pack q)))
  · let q : Disk n × unitInterval := (x,1)
    let y : Rim (n+1) := ⟨(pack q).val,pack_cap x 1 (Or.inr rfl)⟩
    exact (eq q y.property).trans ((h1 y (time_pack q)).trans (congrArg (p ∘ a) (base_pack q)))

/-- An equivariant cellular self-map of a contractible free model
is equivariantly homotopic to the identity with a one-dimension shift. -/
theorem shift [ContractibleSpace E] (hf : ∀ g x, A.run g x = x → g = 1)
    (p : E → E) (cp : Continuous p) (ep : ∀ g x, p (A.run g x) = A.run g (p x))
    (sp : ∀ n : ℕ, MapsTo p (skeleton (univ : Set E) (n : ℕ∞)) (skeleton (univ : Set E) (n : ℕ∞))) :
    ∃ H : E → C(unitInterval,E), Continuous H ∧ (∀ g x t, H (A.run g x) t = A.run g (H x t)) ∧
      (∀ x, H x 0 = x ∧ H x 1 = p x) ∧ ∀ (n : ℕ) x, x ∈ skeleton (univ : Set E) (n : ℕ∞) →
        ∀ t, H x t ∈ skeleton (univ : Set E) ((n+1:ℕ) : ℕ∞) := by
  let a (g : G) : C(E,E) := ⟨A.run g,A.cont g⟩
  let s (g : G) : C(unitInterval,E) → C(unitInterval,E) := (a g).comp
  have ms (g h : G) (z) : s (g*h) z = s g (s h z) := ContinuousMap.ext (fun _ => A.mul _ _ _)
  have cs (g : G) : Continuous (s g) := ContinuousMap.continuous_postcomp (a g)
  let P (x : E) (z : C(unitInterval,E)) := (z 0 = x ∧ z 1 = p x) ∧
    ∀ k : ℕ, x ∈ skeleton (univ : Set E) (k : ℕ∞) →
      ∀ t, z t ∈ skeleton (univ : Set E) ((k+1 : ℕ) : ℕ∞)
  have hp (g : G) (x z) (h : P x z) : P (A.run g x) (s g z) := by
    refine ⟨⟨congrArg (A.run g) h.1.1,(congrArg (A.run g) h.1.2).trans (ep _ _).symm⟩,?_⟩
    intro k hk t
    have ht := A.maps_skeleton g⁻¹ k hk
    rw [← A.mul,inv_mul_cancel,A.unit] at ht
    exact A.maps_skeleton g (k+1) (h.2 k ht t)
  have ex := A.equivariant_section hf s ms cs ⟨ContinuousMap.const _ (Classical.choice
    (inferInstance : Nonempty E))⟩ P hp (fun n i f cf h => by
      obtain ⟨v,cv,ev,sv⟩ := filtered_paths (d:=d) i p cp sp f cf (fun x => (h x).1)
        (fun x => (h x).2 n (in_skel (d:=d) i (inc x)))
      refine ⟨v,cv,ev,fun x => ⟨⟨(sv x).1,(sv x).2.1⟩,?_⟩⟩
      intro k hk t
      rcases le_or_gt n k with le|lt
      · exact CWComplex.skeleton_mono (ENat.natCast_le_natCast.mpr (Nat.succ_le_succ le))
          ((sv x).2.2 t)
      · let y : Rim n := ⟨x.val,rim_of_lower (d:=d) i x lt hk⟩
        have ey : v x = f y := ev y
        rw [ey]
        exact (h y).2 k hk t)
  obtain ⟨H,cH,eH,hH⟩ := ex
  exact ⟨H,cH,fun g x t => congrArg (fun z : C(unitInterval,E) => z t) (eH g x),
    fun x => (hH x).1,fun k x => (hH x).2 k⟩

end
end Schesler.ChartAction
