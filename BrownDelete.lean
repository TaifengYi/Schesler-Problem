/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownSupport
public import BrownStar
public import SkeletonFills
public import SigmaAscent

@[expose] public section


open Function Metric Topology Topology.CWComplex Set

namespace Schesler.FlagSpace
noncomputable section

variable {V : Type} [LinearOrder V] {R T : V → V → Prop} {m k : ℕ}

def link (R : V → V → Prop) (x y z : V) := R y z ∧ y ≠ x ∧ z ≠ x ∧ R y x ∧ R z x

/-- Change the ambient flag complex without changing the barycentric measure. -/
def recast (T : V → V → Prop) (y : Realization R)
    (h : ∀ u ∈ supp y, ∀ v ∈ supp y, T u v) : Realization T :=
  ⟨y.eval,↥(supp y),inferInstance,Subtype.val,
   ⟨fun u => coeff y u.val,fun _ => coeff_nonneg _ _,by
     rw [Finset.sum_coe_sort]
     exact sum_supp y,fun u v _ _ => h _ u.property _ v.property⟩,by
     funext p
     exact ((Finset.sum_coe_sort (supp y) (fun u => coeff y u * p u)).trans (eval_supp y p)).symm⟩

theorem supp_recast (T : V → V → Prop) (y : Realization R)
    (h : ∀ u ∈ supp y, ∀ v ∈ supp y, T u v) : supp (recast T y h) = supp y := by
  apply Finset.ext
  intro u
  rw [mem_supp,mem_supp]
  rfl

theorem continuous_recast {X : Type} [TopologicalSpace X] [CompactSpace X] {f : X → Realization R}
    (T : V → V → Prop) (cf : Continuous f)
    (h : ∀ t, ∀ u ∈ supp (f t), ∀ v ∈ supp (f t), T u v) :
    Continuous (fun t => recast T (f t) (h t)) := by
  obtain ⟨C,hC⟩ := compact_support (isCompact_range cf)
  have sub (t) : supp (f t) ⊆ C := hC _ (mem_range_self t)
  have zero (t) (v) (hv : v ∉ supp (f t)) : coeff (f t) v = 0 :=
    not_ne_iff.mp (mt (mem_supp _ _).mpr hv)
  let w (t : X) : Weights T (fun i : C => i.val) :=
    ⟨fun i => coeff (f t) i.val,fun i => coeff_nonneg _ _,by
      rw [Finset.sum_coe_sort,← Finset.sum_subset (sub t) (fun v _ hv => zero t v hv)]
      exact sum_supp _, fun i j hi hj =>
        h t _ ((mem_supp _ _).mpr hi) _ ((mem_supp _ _).mpr hj)⟩
  have cw : Continuous w := continuous_param (fun i => (coeff_continuous i.val).comp cf)
  apply (continuous_chart.comp cw).congr
  intro t
  apply ext
  intro p
  change (∑ i : C, coeff (f t) i.val * p i.val) = (f t).eval p
  rw [Finset.sum_coe_sort C (fun u => coeff (f t) u * p u)]
  exact (Finset.sum_subset (sub t) (fun v _ hv => by rw [zero t v hv,zero_mul])).symm.trans
    (eval_supp _ _)

theorem pair_of_mem (y : Realization R) {u v : V} (hu : u ∈ supp y) (hv : v ∈ supp y) :
    R u v := coeff_pair y ((mem_supp _ _).mp hu) ((mem_supp _ _).mp hv)

attribute [local instance] complex

theorem support_skeleton (y : Realization R) :
    y ∈ skeleton (univ : Set (Realization R)) (m : ℕ∞) ↔ (supp y).card ≤ m + 1 := by
  constructor
  · intro hy
    obtain ⟨n,hn,s,z,hz,e⟩ := CWComplex.mem_skeleton_iff.mp hy
    change disk (R := R) (n := n) s z = y at e
    rw [← e,supp_disk _ (mem_ball_zero_iff.mp hz),card_face]
    exact Nat.succ_le_succ (ENat.natCast_le_natCast.mp hn)
  · intro h
    obtain ⟨n,s,z,hz,he⟩ := every_open_cell y
    rw [← he,supp_disk s hz,card_face] at h
    exact CWComplex.mem_skeleton_iff.mpr
      ⟨n,ENat.natCast_le_natCast.mpr (Nat.succ_le_succ_iff.mp h),s,z,
        mem_ball_zero_iff.mpr hz,he⟩

private theorem construct_cells {Z : Type} [TopologicalSpace Z] (ne : Nonempty Z)
    (P : Realization R → Z → Prop)
    (he : ∀ n, n < m → ∀ s : FlagCell R n, ∀ f : Prism.Rim n → Z,
      Continuous f → (∀ t : Prism.Rim n, P (disk s t) (f t)) →
      ∃ u : Prism.Disk n → Z, Continuous u ∧ (∀ t, u (Prism.inc t) = f t) ∧
        ∀ t : Prism.Disk n, P (disk s t) (u t)) :
    ∃ F : Realization R → Z, ContinuousOn F (skeletonLT (univ : Set (Realization R)) (m : ℕ∞)) ∧
      ∀ t ∈ skeletonLT (univ : Set (Realization R)) (m : ℕ∞), P t (F t) := by
  induction m with
  | zero =>
    refine ⟨fun _ => Classical.choice ne,continuousOn_const,?_⟩
    intro t ht
    obtain ⟨n,hn,_⟩ := CWComplex.mem_skeletonLT_iff.mp ht
    exact (Nat.not_lt_zero _ (ENat.natCast_lt_natCast.mp hn)).elim
  | succ n ih =>
    obtain ⟨f,cf,pf⟩ := ih (fun k hk => he k (Nat.lt_succ_of_lt hk))
    let a (s : FlagCell R n) (x : Prism.Rim n) := disk s x
    have ca (s) : Continuous (a s) :=
      (disk_continuous s).comp_continuous continuous_subtypeVal
        (fun x : Prism.Rim n => sphere_subset_closedBall x.property)
    have low (s : FlagCell R n) (x : Prism.Rim n) :
        a s x ∈ skeletonLT (univ : Set (Realization R)) (n : ℕ∞) :=
      CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set (Realization R))) n s
        ⟨x.val,x.property,rfl⟩
    choose u cu eu pu using fun s => he n (Nat.lt_succ_self n) s (f ∘ a s)
      (cf.comp_continuous (ca s) (low s)) (fun x => pf _ (low s x))
    obtain ⟨F,eF,hF⟩ := paste_skeleton (cw := complex R) (n := n) f u eu
    have eq (s : FlagCell R n) (t : Prism.Disk n) : F (disk s t) = u s t := hF s t
    have sub (l : ℕ) (hl : l < n) (s : FlagCell R l) (t : Prism.Disk l) :
        disk s t ∈ skeletonLT (univ : Set (Realization R)) (n : ℕ∞) :=
      CWComplex.skeletonLT_mono (show (l : ℕ∞) + 1 ≤ n by exact_mod_cast hl)
        (CWComplex.closedCell_subset_skeletonLT (C := (univ : Set (Realization R))) l s
          ⟨t.val,t.property,rfl⟩)
    refine ⟨F,continuousOn_skeletonLT (cw := complex R) ?_,?_⟩
    · intro l hl (s : FlagCell R l)
      change Continuous (fun x : Prism.Disk l => F (disk s x))
      rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with e|lt
      · subst l
        simp_rw [eq]
        exact cu _
      · simp_rw [fun t => eF (sub l lt s t)]
        exact cf.comp_continuous (disk_continuous s).domRestrict (sub l lt s)
    · intro y hy
      obtain ⟨l,hl,s,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
      let t : Prism.Disk l := ⟨x,ball_subset_closedBall hx⟩
      change P (disk (R := R) (n := l) s t) (F (disk (R := R) (n := l) s t))
      rcases (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hl)).eq_or_lt with e|lt
      · subst l
        rw [eq _ t]
        exact pu _ _
      · rw [eF (sub l lt s t)]
        exact pf _ (sub l lt s t)

/-- Replace a point meeting x by a point of the link. The boundary of
every incident cell already takes values in the link after processing
its lower-dimensional faces. -/
theorem retract_vertex (x : V)
    (ne : Nonempty (Realization (link R x)))
    (hf : Fills m (univ : Set (Realization (link R x))) univ) :
    ∃ F : Realization R → Realization R,
      ContinuousOn F (skeleton (univ : Set (Realization R)) (m : ℕ∞)) ∧
      ∀ y ∈ skeleton (univ : Set (Realization R)) (m : ℕ∞),
        (x ∉ supp y → F y = y) ∧
        (x ∈ supp y → ∀ v ∈ supp (F y), v ≠ x ∧ R v x) := by
  let P (y z : Realization R) := (x ∉ supp y → z = y) ∧
    (x ∈ supp y → ∀ v ∈ supp z, v ≠ x ∧ R v x)
  have emb (y : Realization (link R x)) : ∀ u ∈ supp y, ∀ v ∈ supp y, R u v :=
    fun _ hu _ hv => (pair_of_mem y hu hv).1
  have nz : Nonempty (Realization R) := ne.map fun y => recast R y (emb y)
  have step (n : ℕ) (hn : n < m+1) (s : FlagCell R n) (f : Prism.Rim n → Realization R)
      (cf : Continuous f) (hp : ∀ t : Prism.Rim n, P (disk s t) (f t)) :
      ∃ u : Prism.Disk n → Realization R, Continuous u ∧ (∀ t, u (Prism.inc t) = f t) ∧
        ∀ t : Prism.Disk n, P (disk s t) (u t) := by
    by_cases e : x ∈ face s
    · have good (t : Prism.Rim n) : ∀ v ∈ supp (f t), v ≠ x ∧ R v x := by
        by_cases h : x ∈ supp (disk s t)
        · exact (hp t).2 h
        rw [(hp t).1 h]
        intro v hv
        have hv' := supp_disk_sub s (mem_sphere_zero_iff_norm.mp t.property).le hv
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv'
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp e
        exact ⟨fun eq => h (eq ▸ hv),hi ▸ hj ▸ s.property i j⟩
      have toL (t : Prism.Rim n) : ∀ u ∈ supp (f t), ∀ v ∈ supp (f t), link R x u v := by
        intro u hu v hv
        exact ⟨pair_of_mem _ hu hv,(good _ _ hu).1,(good _ _ hv).1,
          (good _ _ hu).2,(good _ _ hv).2⟩
      obtain ⟨u,cu,eu⟩ := fills_disk ne hf (Nat.lt_succ_iff.mp hn) _
        (continuous_recast _ cf toL)
      let U (t : Prism.Disk n) := recast R (u t) (emb (u t))
      have Ue (t : Prism.Rim n) : U (Prism.inc t) = f t := by
        apply ext
        intro p
        exact congrArg (fun y : Realization (link R x) => y.eval p) (eu t)
      refine ⟨U,continuous_recast _ cu (fun t => emb (u t)),Ue,fun t => ⟨?_,?_⟩⟩
      · intro h
        have ht : ‖t.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp t.property)
          (not_lt.mp fun hl => h ((supp_disk s hl).symm ▸ e))
        let w : Prism.Rim n := ⟨t.val,mem_sphere_zero_iff_norm.mpr ht⟩
        exact (Ue w).trans ((hp w).1 h)
      · intro _ v hv
        unfold U at hv
        rw [supp_recast] at hv
        have h := pair_of_mem _ hv hv
        exact ⟨h.2.1,h.2.2.2.1⟩
    · refine ⟨fun t => disk s t,(disk_continuous s).domRestrict,fun t => ?_,fun t => ⟨?_,?_⟩⟩
      · exact ((hp t).1 (fun h => e
          (supp_disk_sub _ (mem_sphere_zero_iff_norm.mp t.property).le h))).symm
      · exact fun _ => rfl
      · exact fun h => (e (supp_disk_sub _ (mem_closedBall_zero_iff.mp t.property) h)).elim
  have h := construct_cells (m := m+1) nz P step
  rw [Nat.cast_succ] at h
  exact h

/-- Lower the dimension without introducing vertices outside the union of
the original supports. Work in that induced subcomplex throughout. -/
theorem lower_disk (hk : k ≤ m) {f : Prism.Disk k → Realization R}
    (cf : Continuous f) (hb : ∀ t : Prism.Rim k, (supp (f (Prism.inc t))).card ≤ m+1) :
    ∃ g : Prism.Disk k → Realization R, Continuous g ∧
      (∀ t, g (Prism.inc t) = f (Prism.inc t)) ∧
      ∀ p, (supp (g p)).card ≤ m+1 ∧ ∀ z ∈ supp (g p), ∃ q, z ∈ supp (f q) := by
  let P (u : V) := ∃ t, u ∈ supp (f t)
  let T (u v : V) := R u v ∧ P u ∧ P v
  have ht (t) : ∀ u ∈ supp (f t), ∀ v ∈ supp (f t), T u v :=
    fun _ hu _ hv => ⟨pair_of_mem _ hu hv,⟨t,hu⟩,⟨t,hv⟩⟩
  let F t := recast T (f t) (ht t)
  have cF : Continuous F := continuous_recast _ cf ht
  obtain ⟨g,cg,hg,eg⟩ := Lowering.relative_disk (complex T) hk cF
  have hr (t) : ∀ u ∈ supp (g t), ∀ v ∈ supp (g t), R u v :=
    fun _ hu _ hv => (pair_of_mem _ hu hv).1
  refine ⟨_,continuous_recast _ cg hr,fun t => ?_,fun p => ?_⟩
  · have e : g (Prism.inc t) = F (Prism.inc t) := eg _ ((support_skeleton _).mpr (by
      unfold F
      rw [supp_recast]
      exact hb t))
    exact ext (fun z => congrArg (fun u : Realization T => u.eval z) e)
  · rw [supp_recast]
    exact ⟨(support_skeleton _).mp (hg p),fun z hz => (pair_of_mem _ hz hz).2.1⟩

/-- Push a disk away from one vertex. Every newly introduced vertex
belongs to its link. The boundary is fixed pointwise. -/
theorem delete_vertex (x : V)
    (ne : Nonempty (Realization (link R x)))
    (hf : Fills m (univ : Set (Realization (link R x))) univ)
    (hk : k ≤ m) {f : Prism.Disk k → Realization R}
    (cf : Continuous f) (hb : ∀ t : Prism.Rim k, x ∉ supp (f (Prism.inc t)) ∧
      (supp (f (Prism.inc t))).card ≤ m+1) :
    ∃ g : Prism.Disk k → Realization R, Continuous g ∧
      (∀ t, g (Prism.inc t) = f (Prism.inc t)) ∧
      ∀ p, x ∉ supp (g p) ∧ ∀ z ∈ supp (g p), R z x ∨ ∃ q, z ∈ supp (f q) := by
  obtain ⟨g,cg,eg,hg⟩ := lower_disk hk cf (fun t => (hb t).2)
  obtain ⟨F,cF,hF⟩ := retract_vertex x ne hf
  have low (t) := (support_skeleton (m := m) (g t)).mpr (hg t).1
  refine ⟨F ∘ g,cF.comp_continuous cg low,fun t => ?_,fun t => ?_⟩
  · exact ((hF _ (low _)).1 (by rw [eg]; exact (hb t).1)).trans (eg t)
  · by_cases h : x ∈ supp (g t)
    · have ht := (hF _ (low t)).2 h
      exact ⟨fun e => (ht _ e).1 rfl,fun _ e => Or.inl (ht _ e).2⟩
    · simp only [comp_apply,(hF _ (low t)).1 h]
      exact ⟨h,fun z hz => Or.inr ((hg t).2 _ hz)⟩

/-- A sphere can be deformed into the skeleton of its own dimension. -/
theorem lower_sphere {f : Lowering.Sph k → Realization R} (cf : Continuous f) :
    ∃ H : unitInterval × Lowering.Sph k → Realization R, Continuous H ∧
      (∀ t, H (0,t) = f t) ∧ ∀ t, (supp (H (1,t))).card ≤ k+1 := by
  obtain ⟨N,hN⟩ := Lowering.bounded_dimension (complex R) (isCompact_range cf)
  induction N generalizing f with
  | zero =>
    refine ⟨fun p => f p.2,cf.comp continuous_snd,fun _ => rfl,fun t => ?_⟩
    exact (support_skeleton _).mp (CWComplex.skeleton_mono
      (ENat.natCast_le_natCast.mpr (Nat.zero_le k)) (hN (mem_range_self t)))
  | succ N ih =>
    by_cases e : N+1 ≤ k
    · refine ⟨fun p => f p.2,cf.comp continuous_snd,fun _ => rfl,fun t => ?_⟩
      exact (support_skeleton _).mp (CWComplex.skeleton_mono
        (ENat.natCast_le_natCast.mpr e) (hN (mem_range_self t)))
    obtain ⟨H,cH,h0,h1,_⟩ := Lowering.lower (complex R) (not_le.mp e) cf
      (fun t => hN (mem_range_self t))
    let F (t : Lowering.Sph k) := H (1,t)
    have cF : Continuous F := cH.comp (continuous_const.prodMk continuous_id)
    obtain ⟨J,cJ,j0,j1⟩ := ih cF (by
      rintro _ ⟨t,rfl⟩
      have ht := h1 t
      rw [Nat.cast_succ] at ht
      exact ht)
    obtain ⟨U,cU,u0,u1,_⟩ := join_controlled (h := fun _ => 0) (u := 0) H J cH cJ
      (fun t => (j0 t).symm) (fun _ => le_rfl) (fun _ => le_rfl)
    exact ⟨U,cU,fun t => (u0 t).trans (h0 t),fun t => by rw [u1]; exact j1 t⟩

theorem fills_of_low
    (h : ∀ k < m, ∀ f : Lowering.Sph k → Realization R, Continuous f →
      (∀ t, (supp (f t)).card ≤ k+1) →
      ∃ y : Realization R, ∃ H : unitInterval × Lowering.Sph k → Realization R,
        Continuous H ∧ (∀ t, H (0,t) = f t) ∧ (∀ t, H (1,t) = y)) :
    Fills m (univ : Set (Realization R)) univ := by
  intro k hk f cf _
  obtain ⟨H,cH,h0,h1⟩ := lower_sphere cf
  obtain ⟨y,J,cJ,j0,j1⟩ := h k hk (fun t => H (1,t))
    (cH.comp (continuous_const.prodMk continuous_id)) h1
  obtain ⟨U,cU,u0,u1,_⟩ := join_controlled (h := fun _ => 0) (u := 0) H J cH cJ
    (fun t => (j0 t).symm) (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨y,U,cU,fun t => (u0 t).trans (h0 t),fun t => (u1 t).trans (j1 t),fun _ => mem_univ _⟩

open Prism

private def inStar (x : V) (y : Realization R) := ∀ v ∈ supp y, R v x ∧ R x v

private theorem star_paths {n : ℕ} (x : V) (hx : R x x)
    (a b : Disk n → Realization R) (ca : Continuous a) (cb : Continuous b)
    (f : Rim n → C(unitInterval, Realization R)) (cf : Continuous f)
    (he : ∀ t, f t 0 = a (inc t) ∧ f t 1 = b (inc t))
    (ha : ∀ t, inStar x (a t)) (hb : ∀ t, inStar x (b t))
    (hs : ∀ t z, inStar x (f t z)) :
    ∃ u : Disk n → C(unitInterval, Realization R), Continuous u ∧
      (∀ t, u (inc t) = f t) ∧ ∀ t, u t 0 = a t ∧ u t 1 = b t ∧
        ∀ z, inStar x (u t z) := by
  obtain ⟨F,cF,h0,h1,hs'⟩ := boundary a b ca cb f cf he
  have hf (p : Rim (n+1)) : inStar x (F p) := by
    rcases rim_cases p with h|h|h
    · rw [hs' p h]
      exact hs _ _
    · rw [h0 p h]
      exact ha _
    · rw [h1 p h]
      exact hb _
  obtain ⟨U,cU,hU,hu⟩ := star_disk x hx cF hf
  let u : C(Disk n × unitInterval, Realization R) := ⟨U ∘ pack, cU.comp continuous_pack⟩
  have eq (p : Disk n × unitInterval)
      (h : (pack p).val ∈ sphere (0 : Fin (n+1) → ℝ) 1) :
      u p = F ⟨(pack p).val,h⟩ := hU ⟨(pack p).val,h⟩
  refine ⟨u.curry,u.curry.continuous,?_,fun t => ⟨?_,?_,fun z => hu (pack (t,z))⟩⟩
  · intro t
    apply ContinuousMap.ext
    intro z
    let p : Disk n × unitInterval := (inc t,z)
    let y : Rim (n+1) := ⟨(pack p).val,pack_side t z⟩
    have ed : base (inc y) = inc t := base_pack p
    have et : time (inc y) = z := time_pack p
    have hm : (base (inc y)).val ∈ sphere (0 : Fin n → ℝ) 1 := ed.symm ▸ t.property
    have ex : (⟨(base (inc y)).val,hm⟩ : Rim n) = t :=
      Subtype.ext (congrArg (fun d : Disk n => d.val) ed)
    exact (eq p y.property).trans ((hs' y hm).trans (by rw [ex,et]))
  · let p : Disk n × unitInterval := (t,0)
    let y : Rim (n+1) := ⟨(pack p).val,pack_cap t 0 (Or.inl rfl)⟩
    exact (eq p y.property).trans ((h0 y (time_pack p)).trans (congrArg a (base_pack p)))
  · let p : Disk n × unitInterval := (t,1)
    let y : Rim (n+1) := ⟨(pack p).val,pack_cap t 1 (Or.inr rfl)⟩
    exact (eq p y.property).trans ((h1 y (time_pack p)).trans (congrArg b (base_pack p)))

/-- A retraction chosen on the skeleton is homotopic there to the
inclusion, relative to all faces disjoint from the removed vertex. -/
theorem vertex_homotopy (x : V) (hs : ∀ a b, R a b → R b a)
    (ne : Nonempty (Realization (link R x)))
    (hf : Fills m (univ : Set (Realization (link R x))) univ) :
    ∃ H : Realization R → C(unitInterval,Realization R),
      ContinuousOn H (skeleton (univ : Set (Realization R)) (m : ℕ∞)) ∧
      ∀ y ∈ skeleton (univ : Set (Realization R)) (m : ℕ∞),
        H y 0 = y ∧ x ∉ supp (H y 1) ∧ (x ∉ supp y → ∀ z, H y z = y) := by
  obtain ⟨F,cF,hF⟩ := retract_vertex x ne hf
  let P (y : Realization R) (p : C(unitInterval,Realization R)) := p 0 = y ∧ p 1 = F y ∧
    (x ∉ supp y → ∀ z, p z = y) ∧ (x ∈ supp y → ∀ z, inStar x (p z))
  have step (n : ℕ) (hn : n < m+1) (s : FlagCell R n) (f : Rim n → C(unitInterval,Realization R))
      (cf : Continuous f) (hp : ∀ t : Rim n, P (disk s t) (f t)) :
      ∃ u : Disk n → C(unitInterval,Realization R), Continuous u ∧ (∀ t, u (inc t) = f t) ∧
        ∀ t : Disk n, P (disk s t) (u t) := by
    let a (t : Disk n) := disk s t
    have ca : Continuous a := (disk_continuous _).domRestrict
    have low (t : Disk n) : a t ∈ skeleton (univ : Set (Realization R)) (m : ℕ∞) :=
      CWComplex.skeleton_mono (ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hn))
        (CWComplex.closedCell_subset_skeleton (C := (univ : Set (Realization R))) n s
          ⟨t.val,t.property,rfl⟩)
    by_cases e : x ∈ face s
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp e
      have hxx : R x x := by rw [← hi]; exact s.property i i
      have ha (t) : inStar x (a t) := by
        intro v hv
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp
          (supp_disk_sub s (mem_closedBall_zero_iff.mp t.property) hv)
        rw [← hj,← hi]
        exact ⟨s.property j i,s.property i j⟩
      have hb (t) : inStar x (F (a t)) := by
        by_cases h : x ∈ supp (a t)
        · intro v hv
          have h' := ((hF _ (low t)).2 h v hv).2
          exact ⟨h',hs _ _ h'⟩
        · rw [(hF _ (low t)).1 h]
          exact ha t
      have hc (t z) : inStar x (f t z) := by
        by_cases h : x ∈ supp (disk s t)
        · exact (hp t).2.2.2 h z
        · rw [(hp t).2.2.1 h z]
          exact ha (inc t)
      obtain ⟨u,cu,eu,pu⟩ := star_paths x hxx a (F ∘ a) ca (cF.comp_continuous ca low) f cf
        (fun t => ⟨(hp t).1,(hp t).2.1⟩) ha hb hc
      refine ⟨u,cu,eu,fun t => ⟨(pu t).1,(pu t).2.1,?_,fun _ => (pu t).2.2⟩⟩
      intro h z
      have ht : ‖t.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp t.property)
        (not_lt.mp fun hl => h ((supp_disk s hl).symm ▸ e))
      let w : Rim n := ⟨t.val,mem_sphere_zero_iff_norm.mpr ht⟩
      exact (congrArg (fun q : C(unitInterval,Realization R) => q z) (eu w)).trans
        ((hp w).2.2.1 h z)
    · have no (t : Disk n) : x ∉ supp (a t) :=
        fun h => e (supp_disk_sub s (mem_closedBall_zero_iff.mp t.property) h)
      let u : C(Disk n × unitInterval,Realization R) := ⟨a ∘ Prod.fst,ca.comp continuous_fst⟩
      refine ⟨u.curry,u.curry.continuous,fun t => ?_,fun t =>
        ⟨rfl,((hF _ (low t)).1 (no t)).symm,fun _ _ => rfl,fun h => (no t h).elim⟩⟩
      exact ContinuousMap.ext (fun z => ((hp t).2.2.1 (no (inc t)) z).symm)
  have nz : Nonempty (Realization R) := ne.map fun y =>
    recast R y (fun _ hu _ hv => (pair_of_mem y hu hv).1)
  have h := construct_cells (m := m+1) (nz.map (ContinuousMap.const unitInterval)) P step
  rw [Nat.cast_succ] at h
  obtain ⟨H,cH,pH⟩ := h
  refine ⟨H,cH,fun y hy => ⟨(pH y hy).1,?_,(pH y hy).2.2.1⟩⟩
  rw [(pH y hy).2.1]
  by_cases e : x ∈ supp y
  · exact fun h => ((hF y hy).2 e x h).1 rfl
  · rwa [(hF y hy).1 e]

/-- Attach the cone on an (m−1)-connected link. If every sphere avoiding
the new vertex fills in the ambient complex through dimension m, then
the enlarged complex is m-connected. -/
theorem add_vertex (x : V) (hs : ∀ a b, R a b → R b a)
    (ne : Nonempty (Realization (link R x)))
    (hf : Fills m (univ : Set (Realization (link R x))) univ)
    (away : ∀ k ≤ m, ∀ f : Lowering.Sph k → Realization R, Continuous f →
      (∀ t, x ∉ supp (f t)) → ∃ y : Realization R, ∃ H : unitInterval × Lowering.Sph k → Realization R,
        Continuous H ∧ (∀ t, H (0,t) = f t) ∧ (∀ t, H (1,t) = y)) :
    Fills (m+1) (univ : Set (Realization R)) univ := by
  obtain ⟨H,cH,hH⟩ := vertex_homotopy x hs ne hf
  apply fills_of_low
  intro k hk f cf h
  have le := Nat.lt_succ_iff.mp hk
  have low (t) := (support_skeleton (m := m) (f t)).mpr
    ((h t).trans (Nat.succ_le_succ le))
  let J : unitInterval × Lowering.Sph k → Realization R := fun p => H (f p.2) p.1
  have cJ : Continuous J :=
    ((cH.comp_continuous cf low).comp continuous_snd).eval continuous_fst
  obtain ⟨y,U,cU,u0,u1⟩ := away k le (fun t => H (f t) 1)
    ((cH.comp_continuous cf low).eval continuous_const) (fun t => (hH _ (low t)).2.1)
  obtain ⟨W,cW,w0,w1,_⟩ := join_controlled (h := fun _ => 0) (u := 0) J U cJ cU
    (fun t => (u0 t).symm) (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨y,W,cW,fun t => (w0 t).trans (hH _ (low t)).1,fun t => (w1 t).trans (u1 t)⟩

end
end Schesler.FlagSpace
