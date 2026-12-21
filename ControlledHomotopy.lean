/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaAscent

@[expose] public section


open Function Metric Topology Topology.CWComplex Set
namespace Schesler
noncomputable section
namespace Prism

variable {Z : Type} [TopologicalSpace Z] {m n : ℕ} {V W : Set Z}

/-- Cone off a sphere while retaining the prescribed range of the nullhomotopy. -/
theorem controlled_disk (hf : Fills m V W) (hn : n < m)
    (f : Rim (n+1) → Z) (hc : Continuous f) (hv : ∀ x, f x ∈ V) :
    ∃ u : Disk (n+1) → Z, Continuous u ∧
      (∀ x : Rim (n+1), u (inc x) = f x) ∧ ∀ x, u x ∈ W := by
  obtain ⟨z,h,ch,h0,h1,hw⟩ := hf n hn f hc hv
  let S := ↥(sphere (0 : Fin (n+1) → ℝ) 1)
  let B := ↥(closedBall (0 : Fin (n+1) → ℝ) 1)
  have rad (t : unitInterval) (x : S) : ‖(t : ℝ) • x.val‖ = (t : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1, mem_sphere_zero_iff_norm.mp x.property,
      mul_one]
  let q : unitInterval × S → B := fun p =>
    ⟨(p.1 : ℝ) • p.2.val, mem_closedBall_zero_iff.mpr ((rad _ _).le.trans p.1.property.2)⟩
  have cq : Continuous q :=
    ((continuous_subtypeVal.comp continuous_fst).smul
     (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  have sq : Surjective q := by
    intro x
    by_cases e : x.val = 0
    · obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : Fin (n+1) → ℝ))).mpr
        (zero_le_one : (0 : ℝ) ≤ 1)
      exact ⟨(0,⟨v,hv⟩), Subtype.ext ((zero_smul ℝ v).trans e.symm)⟩
    · have nx := (norm_ne_zero_iff.mpr e)
      refine ⟨(⟨‖x.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp x.property⟩,
        ⟨‖x.val‖⁻¹ • x.val, mem_sphere_zero_iff_norm.mpr ?_⟩),
        Subtype.ext (smul_inv_smul₀ nx x.val)⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x.val)),
        inv_mul_cancel₀ nx]
  let H : unitInterval × S → Z := fun p => h (unitInterval.symm p.1,p.2)
  have cH : Continuous H := ch.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  have eqH : ∀ p p', q p = q p' → H p = H p' := by
    rintro ⟨t,x⟩ ⟨u,y⟩ he
    have es : (t : ℝ) • x.val = (u : ℝ) • y.val := congrArg Subtype.val he
    have et : t = u := Subtype.ext <| (rad t x).symm.trans <|
      (congrArg norm es).trans (rad u y)
    subst u
    by_cases e : (t : ℝ) = 0
    · have ht : t = 0 := Subtype.ext e
      subst t
      change h (unitInterval.symm 0,x) = h (unitInterval.symm 0,y)
      rw [unitInterval.symm_zero,h1,h1]
    · have xy : x = y := Subtype.ext <| (inv_smul_smul₀ e x.val).symm.trans <|
        (congrArg (fun v => (t : ℝ)⁻¹ • v) es).trans (inv_smul_smul₀ e y.val)
      subst y
      rfl
  let U := H ∘ surjInv sq
  have eU : U ∘ q = H := funext fun p => eqH _ p (surjInv_eq sq _)
  refine ⟨U, (cq.isClosedMap.isQuotientMap cq sq).continuous_iff.mpr (eU.symm ▸ cH), ?_,fun _ => hw _⟩
  intro x
  have e : q (1,x) = inc x :=
    Subtype.ext (one_smul ℝ x.val)
  rw [← e, show U (q (1,x)) = H (1,x) from congrFun eU (1,x)]
  change h (unitInterval.symm 1,x) = f x
  rw [unitInterval.symm_one,h0]

/-- A simultaneous extension of paths, keeping the entire prism in the
target region, provided both caps and all the sides start in the source region. -/
theorem controlled_paths (hf : Fills m V W) (hn : n < m)
    (a b : Disk n → Z) (ca : Continuous a) (cb : Continuous b)
    (f : Rim n → C(unitInterval, Z)) (cf : Continuous f)
    (he : ∀ x, f x 0 = a (inc x) ∧ f x 1 = b (inc x))
    (ha : ∀ x, a x ∈ V) (hb : ∀ x, b x ∈ V) (hp : ∀ x t, f x t ∈ V) :
    ∃ u : Disk n → C(unitInterval, Z), Continuous u ∧ (∀ x, u (inc x) = f x) ∧
      ∀ x, (u x 0 = a x ∧ u x 1 = b x) ∧ ∀ t, u x t ∈ W := by
  obtain ⟨F,cF,h0,h1,hs⟩ := boundary a b ca cb f cf he
  have hf' (x) : F x ∈ V := by
    rcases rim_cases x with hx|hx|hx
    · rw [hs x hx]
      exact hp _ _
    · rw [h0 x hx]
      exact ha _
    · rw [h1 x hx]
      exact hb _
  obtain ⟨U,cU,hU,wU⟩ := controlled_disk hf hn F cF hf'
  let u : C(Disk n × unitInterval, Z) := ⟨U ∘ pack, cU.comp continuous_pack⟩
  have eq (p : Disk n × unitInterval)
      (h : (pack p).val ∈ sphere (0 : Fin (n+1) → ℝ) 1) :
      u p = F ⟨(pack p).val,h⟩ := hU ⟨(pack p).val,h⟩
  refine ⟨u.curry,u.curry.continuous,?_,fun x => ⟨⟨?_,?_⟩,fun t => wU (pack (x,t))⟩⟩
  · intro x
    ext t
    let p : Disk n × unitInterval := (inc x,t)
    let y : Rim (n+1) := ⟨(pack p).val,pack_side x t⟩
    have ed : base (inc y) = inc x := base_pack p
    have et : time (inc y) = t := time_pack p
    have hm : (base (inc y)).val ∈ sphere (0 : Fin n → ℝ) 1 := ed.symm ▸ x.property
    have ex : (⟨(base (inc y)).val,hm⟩ : Rim n) = x := Subtype.ext (congrArg (fun d : Disk n => d.val) ed)
    exact (eq p y.property).trans ((hs y hm).trans (by rw [ex,et]))
  · let p : Disk n × unitInterval := (x,0)
    let y : Rim (n+1) := ⟨(pack p).val,pack_cap x 0 (Or.inl rfl)⟩
    exact (eq p y.property).trans ((h0 y (time_pack p)).trans (congrArg a (base_pack p)))
  · let p : Disk n × unitInterval := (x,1)
    let y : Rim (n+1) := ⟨(pack p).val,pack_cap x 1 (Or.inr rfl)⟩
    exact (eq p y.property).trans ((h1 y (time_pack p)).trans (congrArg b (base_pack p)))

end Prism

/-- Contract the map on the entire lower skeleton. A single height cutoff applies
simultaneously on every cell of the specified subcomplex, even when it is infinite. -/
theorem controlled_homotopy {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (cw : CWComplex (Set.univ : Set X)) {m : ℕ} {f : X → Y} {h : Y → ℝ}
    {A : Set X} {t : ℝ} (cf : ContinuousOn f (skeletonLT (Set.univ : Set X) (m : ℕ∞)))
    (ca : ∀ n < m, ∀ i : cw.cell n,
      ((openCell (C := (Set.univ : Set X)) n i) ∩ A).Nonempty →
        closedCell (C := (Set.univ : Set X)) n i ⊆ A)
    (ha : ∀ x ∈ A, t ≤ h (f x)) (y : Y) (hy : t ≤ h y)
    (hf : Fills m (Set.univ : Set Y) Set.univ)
    (hs : ∀ t, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y}) :
    ∃ (u : ℝ) (H : unitInterval × X → Y), u ≤ t ∧
      ContinuousOn H (Set.univ ×ˢ (skeletonLT (Set.univ : Set X) (m : ℕ∞) : Set X)) ∧
      (∀ x ∈ (skeletonLT (Set.univ : Set X) (m : ℕ∞) : Set X),
        H (0,x) = f x ∧ H (1,x) = y) ∧
      ∀ a, ∀ x ∈ A, x ∈ (skeletonLT (Set.univ : Set X) (m : ℕ∞) : Set X) → u ≤ h (H (a,x)) := by
  let S (n : ℕ) := (skeletonLT (Set.univ : Set X) (n : ℕ∞) : Set X)
  have low {k n : ℕ} (hk : k < n) (i : cw.cell k) (x : Prism.Disk k) :
      cw.map k i x ∈ S n :=
    CWComplex.skeletonLT_mono (show (k : ℕ∞) + 1 ≤ n by exact_mod_cast hk)
      (CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) k i ⟨x.val,x.property,rfl⟩)
  have step (n : ℕ) (hn : n ≤ m) : ∃ (v : ℝ) (p : X → C(unitInterval,Y)),
      v ≤ t ∧ ContinuousOn p (S n) ∧
      ∀ x ∈ S n, (p x 0 = f x ∧ p x 1 = y) ∧ (x ∈ A → ∀ a, v ≤ h (p x a)) := by
    induction n with
    | zero =>
      refine ⟨t,fun _ => ContinuousMap.const _ y,le_rfl,continuousOn_const,?_⟩
      intro x hx
      obtain ⟨k,hk,_⟩ := CWComplex.mem_skeletonLT_iff.mp hx
      exact (Nat.not_lt_zero _ (ENat.natCast_lt_natCast.mp hk)).elim
    | succ n ih =>
      obtain ⟨v,p,hv,cp,hp⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨u,hu,hfill⟩ := hs v
      let B (i : cw.cell n) := ((openCell (C := (Set.univ : Set X)) n i) ∩ A).Nonempty
      have fr (i : cw.cell n) (x : Prism.Rim n) : cw.map n i x ∈ S n :=
        CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n i ⟨x.val,x.property,rfl⟩
      have ex (i : cw.cell n) : ∃ w : Prism.Disk n → C(unitInterval,Y), Continuous w ∧
          (∀ x, w (Prism.inc x) = p (cw.map n i x)) ∧
          ∀ x : Prism.Disk n, (w x 0 = f (cw.map n i x) ∧ w x 1 = y) ∧
            (B i → ∀ a, u ≤ h (w x a)) := by
        let d (x : Prism.Disk n) := cw.map n i x
        have cd : Continuous d := (cw.continuousOn n i).domRestrict
        let q (x : Prism.Rim n) := p (cw.map n i x)
        have cq : Continuous q :=
          cp.comp_continuous (cd.comp Prism.continuous_inc) (fr i)
        have eq (x : Prism.Rim n) : q x 0 = (f ∘ d) (Prism.inc x) ∧ q x 1 = y :=
          (hp _ (fr i x)).1
        have cf' : Continuous (f ∘ d) := cf.comp_continuous cd (low hn i)
        by_cases bi : B i
        · have da (x : Prism.Disk n) : d x ∈ A := ca n hn i bi ⟨x.val,x.property,rfl⟩
          obtain ⟨w,cw',ew,hw⟩ := Prism.controlled_paths hfill hn (f ∘ d) (fun _ => y)
            cf' continuous_const q cq eq (fun x => hv.trans (ha _ (da x)))
            (fun _ => hv.trans hy) (fun x a => (hp _ (fr i x)).2 (da (Prism.inc x)) a)
          exact ⟨w,cw',ew,fun x => ⟨(hw x).1,fun _ => (hw x).2⟩⟩
        · obtain ⟨w,cw',ew,hw⟩ := Prism.paths ⟨y⟩ hf hn (f ∘ d) (fun _ => y)
            cf' continuous_const q cq eq
          exact ⟨w,cw',ew,fun x => ⟨hw x,fun b => (bi b).elim⟩⟩
      choose w cw' ew hw using ex
      obtain ⟨P,hP,hW⟩ := paste_skeleton (cw := cw) p w ew
      refine ⟨u,P,hu.trans hv,continuousOn_skeletonLT (cw := cw) ?_,?_⟩
      · intro k hk i
        rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with e | hkn
        · subst k
          simp_rw [hW i]
          exact cw' _
        · have eq (x : Prism.Disk k) := hP (low hkn i x)
          simp_rw [eq]
          exact cp.comp_continuous (cw.continuousOn k i).domRestrict (low hkn i)
      · intro z hz
        obtain ⟨k,hk,i,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hz
        let b : Prism.Disk k := ⟨x,ball_subset_closedBall hx⟩
        change ((P (cw.map k i x)) 0 = f (cw.map k i x) ∧ (P (cw.map k i x)) 1 = y) ∧
          (cw.map k i x ∈ A → ∀ a, u ≤ h ((P (cw.map k i x)) a))
        rcases (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hk)).eq_or_lt with e | hkn
        · subst k
          have e : P (cw.map n i x) = w i b := hW i b
          rw [e]
          exact ⟨(hw i b).1,fun ha' => (hw i b).2 ⟨_,⟨x,hx,rfl⟩,ha'⟩⟩
        · have hlow := low hkn i b
          have e : P (cw.map k i x) = p (cw.map k i x) := hP hlow
          rw [e]
          exact ⟨(hp _ hlow).1,fun ha' a => hu.trans ((hp _ hlow).2 ha' a)⟩
  obtain ⟨u,p,hu,cp,hp⟩ := step m le_rfl
  refine ⟨u,fun z => p z.2 z.1,hu,?_,fun x hx => (hp x hx).1,
    fun a x ha' hx => (hp x hx).2 ha' a⟩
  have c : ContinuousOn (fun z : unitInterval × X => p z.2) (univ ×ˢ S m) :=
    cp.comp continuous_snd.continuousOn (fun _ e => e.2)
  exact c.eval continuous_fst.continuousOn

end
end Schesler
