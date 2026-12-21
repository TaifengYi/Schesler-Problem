module

public import Solution

@[expose] public section


/-!
Cellular approximation for spheres in a finite dimensional CW complex.
The cube sphere has a cover by arbitrarily fine boxes in k+1 families,
each family pairwise disjoint. This allows us to push a map off the origin
in each top cell by controlling one output coordinate per family.
-/
open Metric Topology Set Function Filter
noncomputable section
namespace Schesler
namespace Lowering

abbrev Cube (m : ℕ) := Fin m → ℝ
abbrev Sph (k : ℕ) := ↥(sphere (0 : Cube (k+1)) 1)
variable {m k : ℕ}

private theorem max_coord {v : Cube m} (hv : 0 < ‖v‖) : ∃ i, ‖v i‖ = ‖v‖ := by
  by_contra! h
  exact (lt_irrefl ‖v‖) ((pi_norm_lt_iff hv).mpr fun i =>
    lt_of_le_of_ne (norm_le_pi_norm v i) (h i))

private def shift (j : Fin m) := ((j.val : ℝ) + 1) / ((m : ℝ) + 1)

private theorem shift_pos (j : Fin m) : 0 < shift j := by unfold shift; positivity
private theorem shift_lt (j : Fin m) : shift j < 1 := by
  unfold shift
  rw [div_lt_one (by positivity : (0:ℝ) < m + 1)]
  exact add_lt_add_left (Nat.cast_lt.mpr j.2) _

private theorem shift_inj : Injective (shift (m := m)) := by
  intro i j hij
  unfold shift at hij
  have := (div_left_inj₀ (by positivity : (m:ℝ)+1 ≠ 0)).mp hij
  exact Fin.ext (Nat.cast_injective (add_right_cancel this))

/-- Each point lies off the grid hyperplanes in at least one family:
one coordinate equals ±1 and is off every shifted grid. -/
private theorem covering (hk : k < m) (n : ℕ) (x : Sph k) :
    ∃ j : Fin m, ∀ i, Int.fract ((n : ℝ) * x.val i) ≠ shift j := by
  by_contra! h
  choose a ha using h
  have hi : Injective a := by
    intro u v huv
    apply shift_inj
    rw [← ha u, huv, ha v]
  obtain ⟨i, hi'⟩ := max_coord (v := x.val) (by rw [norm_eq_of_mem_sphere]; norm_num)
  rw [norm_eq_of_mem_sphere, Real.norm_eq_abs] at hi'
  have hx : Int.fract ((n : ℝ) * x.val i) = 0 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hi' with e|e
    · rw [e, mul_one, Int.fract_natCast]
    · rw [e, mul_neg, mul_one, ← Int.cast_natCast, ← Int.cast_neg, Int.fract_intCast]
  have hs : ¬ Surjective a := by
    intro h'
    obtain ⟨j, hj⟩ := h' i
    have he := ha j
    rw [hj, hx] at he
    exact (shift_pos j).ne he
  have hlt := Fintype.card_lt_of_injective_not_surjective a hi hs
  simp only [Fintype.card_fin] at hlt
  omega

private def code (n : ℕ) (j : Fin m) (x : Sph k) (i : Fin (k+1)) : ℤ :=
  ⌊(n : ℝ) * x.val i - shift j⌋

private theorem box (hk : k < m) (n : ℕ) (x : Sph k) :
    ∃ j : Fin m, ∃ r : ℝ, 0 < r ∧ ∀ y : Sph k, dist y x < r → code n j y = code n j x := by
  obtain ⟨j,hj⟩ := covering hk n x
  refine ⟨j, ?_⟩
  suffices ∀ᶠ y in 𝓝 x, code n j y = code n j x by
    obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp this
    exact ⟨r,hr,fun y hy => he hy⟩
  apply (eventually_all.mpr ?_).mono fun y hy => funext hy
  intro i
  let f := fun y : Sph k => (n : ℝ) * y.val i - shift j
  have hc : Continuous f :=
    (continuous_const.mul ((continuous_apply i).comp continuous_subtypeVal)).sub continuous_const
  have hl : (⌊f x⌋ : ℝ) < f x := by
    refine lt_of_le_of_ne (Int.floor_le _) ?_
    intro he
    apply hj i
    have he' : (n : ℝ) * x.val i = shift j + (⌊f x⌋ : ℝ) := by
      unfold f at *
      linarith
    rw [he',Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨(shift_pos j).le, shift_lt j⟩]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hl),
    hc.continuousAt.eventually (gt_mem_nhds (Int.lt_floor_add_one (f x)))] with y hy hy'
  exact Int.floor_eq_iff.mpr ⟨le_of_lt hy, hy'⟩

private theorem box_small {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 / δ < (n : ℝ))
    {j : Fin m} {x y : Sph k} (h : code n j x = code n j y) : dist x y < δ := by
  have hn' : 0 < (n : ℝ) := (one_div_pos.mpr hδ).trans hn
  have hb := (div_lt_iff₀ hδ).mp hn
  change dist x.val y.val < _
  apply (dist_pi_lt_iff hδ).mpr
  intro i
  rw [Real.dist_eq, abs_lt]
  have hx : (code n j x i : ℝ) ≤ (n:ℝ) * x.val i - shift j := Int.floor_le _
  have hx' : (n:ℝ) * x.val i - shift j < (code n j x i : ℝ) + 1 := Int.lt_floor_add_one _
  rw [h] at hx hx'
  have hy : (code n j y i : ℝ) ≤ (n:ℝ) * y.val i - shift j := Int.floor_le _
  have hy' : (n:ℝ) * y.val i - shift j < (code n j y i : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> apply lt_of_mul_lt_mul_left _ hn'.le <;> linarith

/-- On a compact subset of the sphere, choose a direction field of norm one
which cannot be directly opposite a prescribed map of norm at least 1/2. -/
private theorem field (hk : k < m) {K : Set (Sph k)} (hc : IsCompact K)
    {g : Sph k → Cube m} (hg : ContinuousOn g K) :
    ∃ d : Sph k → Cube m, Continuous d ∧ ∀ x, ‖d x‖ = 1 ∧
      (x ∈ K → ∃ j, (d x j = 1 ∧ -(1/2 : ℝ) < g x j) ∨
        (d x j = -1 ∧ g x j < (1/2 : ℝ))) := by
  classical
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hg) (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  choose c r hr hb using box hk n (k := k)
  have hS : IsCompact (univ : Set (Sph k)) := isCompact_univ
  obtain ⟨s,_,hs⟩ := hS.elim_nhds_subcover (fun x => ball x (r x))
    (fun x _ => ball_mem_nhds _ (hr x))
  let sign := fun (x : Sph k) (j : Fin m) =>
    if ∃ y ∈ K, code n j y = code n j x ∧ 0 ≤ g y j then (1:ℝ) else -1
  let b := fun (x : Sph k) (j : Fin m) (y : Sph k) =>
    if c x = j then max (r x - dist y x) 0 else (0:ℝ)
  let w := fun (y : Sph k) (j : Fin m) => ∑ x ∈ s, b x j y
  let v := fun (y : Sph k) (j : Fin m) => ∑ x ∈ s, sign x j * b x j y
  have bc (x : Sph k) (j : Fin m) : Continuous (b x j) := by
    unfold b
    split
    · exact (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const
    · exact continuous_const
  have vc : Continuous v := continuous_pi fun j => continuous_finsetSum s fun x _ =>
    continuous_const.mul (bc x j)
  have bw (x y : Sph k) (j : Fin m) : 0 ≤ b x j y := by
    unfold b
    split
    · exact le_max_right _ _
    · exact le_rfl
  have wp (y : Sph k) (j : Fin m) : 0 ≤ w y j := Finset.sum_nonneg fun x _ => bw x y j
  have ve (y : Sph k) (j : Fin m) : v y j = sign y j * w y j := by
    unfold v w
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : b x j y = 0
    · rw [h, mul_zero, mul_zero]
    have hxy : code n j y = code n j x := by
      by_cases hj : c x = j
      · rw [← hj]
        apply hb x y
        by_contra! h'
        exact h (by simp [b,hj,max_eq_right (sub_nonpos.mpr h')])
      · exact False.elim (h (ite_eq_right hj))
    simp [sign, hxy]
  have pv (y : Sph k) : 0 < ‖v y‖ := by
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    have hpos : 0 < w y (c x) := by
      exact lt_of_lt_of_le (show 0 < b x (c x) y by
        simpa only [b,ite_true] using
          (lt_max_of_lt_left (sub_pos.mpr (mem_ball.mp hy)) : 0 < max (r x - dist y x) 0))
        (Finset.single_le_sum (fun z _ => bw z y (c x)) hx)
    apply norm_pos_iff.mpr
    intro he
    have he' := ve y (c x)
    rw [he,Pi.zero_apply] at he'
    exact (mul_ne_zero (by unfold sign; split <;> norm_num) hpos.ne') he'.symm
  let d := fun y => ‖v y‖⁻¹ • v y
  refine ⟨d, (vc.norm.inv₀ fun y => (pv y).ne').smul vc, fun x => ?_⟩
  have dn : ‖d x‖ = 1 := by
    rw [show d x = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pv x).le),
      inv_mul_cancel₀ (pv x).ne']
  refine ⟨dn, fun hx => ?_⟩
  obtain ⟨j,hj⟩ := max_coord (v := d x) (by rw [dn]; norm_num)
  rw [dn,Real.norm_eq_abs] at hj
  have hdj : d x j = ‖v x‖⁻¹ * (sign x j * w x j) := by rw [← ve]; rfl
  have hnn := mul_nonneg (inv_nonneg.mpr (pv x).le) (wp x j)
  refine ⟨j, ?_⟩
  unfold sign at hdj
  split at hdj
  · rename_i h
    obtain ⟨y,hy,he,hy'⟩ := h
    have hxy := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1/2)).mp
      (hu y hy x hx (box_small hδ hn he)) j
    rw [Real.dist_eq, abs_lt] at hxy
    rw [one_mul] at hdj
    rw [abs_of_nonneg (hdj.symm ▸ hnn : 0 ≤ d x j)] at hj
    exact Or.inl ⟨hj,by linarith⟩
  · rename_i h
    have hx' : g x j < 0 := lt_of_not_ge (fun he => h ⟨x,hx,rfl,he⟩)
    rw [neg_one_mul,mul_neg] at hdj
    rw [abs_of_nonpos (by linarith : d x j ≤ 0)] at hj
    exact Or.inr ⟨by linarith, by linarith⟩

open Topology.CWComplex
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [cw : CWComplex (univ : Set Y)]

/-- A set meeting each open cell finitely often is closed. -/
private theorem sparse_closed {A : Set Y}
    (ha : ∀ n (i : cw.cell n), (A ∩ openCell (C := (univ : Set Y)) n i).Finite) : IsClosed A := by
  apply cw.closed' A (subset_univ _)
  intro n i
  change IsClosed (A ∩ closedCell (C := (univ : Set Y)) n i)
  rw [← cellFrontier_union_openCell_eq_closedCell,inter_union_distrib_left]
  refine IsClosed.union ?_ (ha n i).isClosed
  obtain ⟨I,hI⟩ := cellFrontier_subset_finite_openCell (C := (univ : Set Y)) n i
  suffices h : (⋃ l < n, ⋃ j ∈ I l, A ∩ openCell (C := (univ : Set Y)) l j).Finite by
    apply Set.Finite.isClosed
    refine h.subset ?_
    rintro x ⟨hx,hx'⟩
    obtain ⟨l,hl,j,hj,hxj⟩ := by
      simpa only [mem_iUnion,exists_prop] using hI hx'
    exact mem_iUnion₂.mpr ⟨l,hl,mem_iUnion₂.mpr ⟨j,hj,hx,hxj⟩⟩
  exact (finite_Iio n).biUnion fun l _ => (I l).finite_toSet.biUnion fun j _ => ha l j

/-- A compact set meets only finitely many open cells, including for
non locally finite CW structures. -/
theorem compact_cells {A : Set Y} (ha : IsCompact A) :
    {c : Σ n, cw.cell n | (A ∩ openCell (C := (univ : Set Y)) c.1 c.2).Nonempty}.Finite := by
  classical
  let B := {c : Σ n, cw.cell n | (A ∩ openCell (C := (univ : Set Y)) c.1 c.2).Nonempty}
  choose x hx using (fun i : B => show ∃ y, y ∈ A ∩ openCell (C := (univ : Set Y)) i.val.1 i.val.2 from i.property)
  have unique (i : B) (n : ℕ) (j : cw.cell n) (h : x i ∈ openCell (C := (univ : Set Y)) n j) :
      i.val = ⟨n,j⟩ := eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨_,(hx i).2,h⟩)
  have hcl (S : Set Y) (hs : S ⊆ range x) : IsClosed S := by
    apply sparse_closed
    intro n j
    apply Set.Subsingleton.finite
    rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
    obtain ⟨i,rfl⟩ := hs ha
    obtain ⟨l,rfl⟩ := hs hb
    exact congrArg x (Subtype.ext ((unique i n j ha').trans (unique l n j hb').symm))
  have hc := ha.of_isClosed_subset (hcl _ (Subset.refl _)) (range_subset_iff.mpr fun i => (hx i).1)
  have hd : IsDiscrete (range x) := by
    constructor
    rw [discreteTopology_iff_forall_isClosed]
    intro S
    have h := (hcl (Subtype.val '' S) (image_subset_iff.mpr fun x _ => x.property)).preimage
      (continuous_subtypeVal (p := (· ∈ range x)))
    simpa [Set.preimage_image_eq _ Subtype.val_injective] using h
  have hi : Injective x := by
    intro a b he
    apply Subtype.ext
    exact unique a _ b.val.2 (by rw [he]; exact (hx b).2)
  have : Finite (range x) := hc.finite hd
  exact Finite.of_injective (Set.rangeFactorization x) (Set.rangeFactorization_injective.mpr hi)

private abbrev disk (m : ℕ) := ↥(closedBall (0 : Cube m) 1)
private abbrev chart (i : cw.cell m) (z : disk m) := cw.map m i z.val

omit [T2Space Y] in
private theorem chart_cont (i : cw.cell m) : Continuous (chart (cw := cw) i) :=
  continuousOn_iff_continuous_domRestrict.mp (cw.continuousOn m i)

private theorem off_zero (hk : k < m) {f : Sph k → Y} (hf : Continuous f) (i : cw.cell m) :
    ∃ d : Sph k → Cube m, Continuous d ∧ ∀ x (z : disk m), f x = cw.map m i z.val →
      z.val + (1 - ‖z.val‖) • d x ≠ 0 := by
  let B := closedBall (0 : Cube m) (1/2)
  let K := f ⁻¹' (cw.map m i '' B)
  have hs : B ⊆ ball (0 : Cube m) 1 := closedBall_subset_ball (by norm_num)
  have hb : B ⊆ (cw.map m i).source := by rw [cw.source_eq]; exact hs
  have hc : IsCompact K := by
    have hj := (isCompact_closedBall (0 : Cube m) (1/2)).image_of_continuousOn
      ((cw.continuousOn m i).mono (hs.trans ball_subset_closedBall))
    exact (hj.isClosed.preimage hf).isCompact
  have hcon : ContinuousOn (fun x => (cw.map m i).symm (f x)) K := by
    apply (cw.continuousOn_symm m i).comp hf.continuousOn
    rintro x ⟨z,hz,e⟩
    rw [← e]
    exact (cw.map m i).map_source (hb hz)
  obtain ⟨d,hd,hd'⟩ := field hk hc hcon
  refine ⟨d,hd,fun x z hz he => ?_⟩
  have hnorm : ‖z.val‖ = 1/2 := by
    have h := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg,norm_smul,(hd' x).1,mul_one,Real.norm_of_nonneg
      (sub_nonneg.mpr (mem_closedBall_zero_iff.mp z.property))] at h
    linarith
  have hz' : z.val ∈ B := mem_closedBall_zero_iff.mpr hnorm.le
  obtain ⟨j,hj⟩ := (hd' x).2 (show x ∈ K from ⟨z.val,hz',hz.symm⟩)
  rw [hz, (cw.map m i).left_inv (hb hz')] at hj
  have e := congrFun he j
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hnorm] at e
  rcases hj with ⟨hj,h⟩|⟨hj,h⟩ <;> rw [hj] at e <;> linarith

private def dest (d z : Cube m) : Cube m :=
  let v := z + (1 - ‖z‖) • d
  ‖v‖⁻¹ • v

private theorem dest_norm {d z : Cube m} (h : z + (1 - ‖z‖) • d ≠ 0) : ‖dest d z‖ = 1 := by
  dsimp [dest]
  rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private def flow (t : unitInterval) (d z : Cube m) :=
  (1 - t.val) • z + t.val • dest d z

private theorem flow_mem (t : unitInterval) (d : Cube m) (z : disk m)
    (h : z.val + (1 - ‖z.val‖) • d ≠ 0) : flow t d z.val ∈ closedBall (0 : Cube m) 1 := by
  apply mem_closedBall_zero_iff.mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, dest_norm h,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg t.2.1]
  have hl := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.property)
    (sub_nonneg.mpr t.2.2)
  linarith

private theorem flow_boundary (t : unitInterval) (d z : Cube m) (h : ‖z‖ = 1) :
    flow t d z = z := by
  have he : dest d z = z := by simp [dest,h]
  rw [flow,he,← add_smul,sub_add_cancel,one_smul]

abbrev Cylinder (k : ℕ) := unitInterval × Sph k
private abbrev Incident (f : Sph k → Y) (i : cw.cell m) :=
  {a : Cylinder k × disk m | f a.1.2 = cw.map m i a.2.val}

private theorem incident_compact {f : Sph k → Y} (hf : Continuous f) (i : cw.cell m) :
    IsCompact (Incident (cw := cw) f i) :=
  (isClosed_eq (hf.comp (continuous_snd.comp continuous_fst))
    ((chart_cont i).comp continuous_snd)).isCompact

omit [T2Space Y] in
private theorem flow_cont {f : Sph k → Y} (i : cw.cell m) {d : Sph k → Cube m}
    (hd : Continuous d) (ho : ∀ x (z : disk m), f x = cw.map m i z.val →
      z.val + (1 - ‖z.val‖) • d x ≠ 0) :
    ContinuousOn (fun a : Cylinder k × disk m =>
      cw.map m i (flow a.1.1 (d a.1.2) a.2.val)) (Incident (cw := cw) f i) := by
  let R := Incident (cw := cw) f i
  have ct : Continuous (fun a : Cylinder k × disk m => (a.1.1 : ℝ)) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
  have cz : Continuous (fun a : Cylinder k × disk m => a.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have cd := hd.comp (continuous_snd.comp (continuous_fst (Y := disk m) (X := Cylinder k)))
  have cv := cz.add ((continuous_const (y := (1:ℝ)) |>.sub cz.norm).smul cd)
  have cn := cv.norm.continuousOn.inv₀ (s := R)
    (fun a ha => norm_ne_zero_iff.mpr (ho _ a.2 ha))
  apply (cw.continuousOn m i).comp
  · exact (((continuous_const.sub ct).smul cz).continuousOn.add
      (ct.continuousOn.smul (cn.smul cv.continuousOn)))
  · exact fun a ha => flow_mem _ _ _ (ho _ a.2 ha)

private theorem cell_homotopy (hk : k < m) {f : Sph k → Y} (hf : Continuous f) (i : cw.cell m) :
    ∃ H : Cylinder k × disk m → Y,
      ContinuousOn H (Incident (cw := cw) f i) ∧
      ∀ a ∈ Incident (cw := cw) f i, H a ∈ closedCell (C := (univ : Set Y)) m i ∧
        (‖a.2.val‖ = 1 → H a = f a.1.2) ∧
        (a.1.1 = 0 → H a = f a.1.2) ∧
        (a.1.1 = 1 → H a ∈ skeletonLT (univ : Set Y) m) := by
  obtain ⟨d,hd,ho⟩ := off_zero hk hf i
  refine ⟨_,flow_cont i hd ho, fun a ha => ?_⟩
  have he : f a.1.2 = cw.map m i a.2.val := ha
  have h := ho _ a.2 he
  refine ⟨⟨_,flow_mem _ _ _ h,rfl⟩,fun hn => ?_,fun h0 => ?_,fun h1 => ?_⟩
  · rw [flow_boundary _ _ _ hn, he]
  · simp [flow,h0,he]
  · apply cellFrontier_subset_skeletonLT (C := (univ : Set Y)) m i
    refine ⟨_, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
    simp [flow,h1,dest_norm h]

omit cw in
/-- Deform into the preceding skeleton, fixing that skeleton pointwise and
moving each other point only within its own closed cell. -/
theorem lower (cw : CWComplex (univ : Set Y)) (hk : k < m)
    {f : Sph k → Y} (hf : Continuous f) (hs : ∀ x, f x ∈ skeleton (univ : Set Y) m) :
    ∃ H : Cylinder k → Y, Continuous H ∧ (∀ x, H (0,x) = f x) ∧
      (∀ x, H (1,x) ∈ skeletonLT (univ : Set Y) m) ∧
      (∀ t x, f x ∈ skeletonLT (univ : Set Y) m → H (t,x) = f x) ∧
      ∀ a, H a = f a.2 ∨ ∃ i : cw.cell m, f a.2 ∈ closedCell (C := (univ : Set Y)) m i ∧
        H a ∈ closedCell (C := (univ : Set Y)) m i := by
  classical
  let L : Set Y := skeletonLT (univ : Set Y) m
  let U := fun i : cw.cell m => openCell (C := (univ : Set Y)) m i
  let I := {i : cw.cell m | (range f ∩ U i).Nonempty}
  have hI : I.Finite := Set.Finite.of_injOn (f := Sigma.mk (β := cw.cell) m)
    (fun _ h => h) sigma_mk_injective.injOn (compact_cells (cw := cw) (isCompact_range hf))
  choose F hF hF' using (fun i : cw.cell m => cell_homotopy (cw := cw) hk hf i)
  have key (x : Sph k) (i : cw.cell m) (z : disk m) (hz : f x = cw.map m i z.val)
      (hl : f x ∉ L) : z.val ∈ (cw.map m i).source := by
    rw [cw.source_eq,mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property) fun he => hl ?_
    exact cellFrontier_subset_skeletonLT (C := (univ : Set Y)) m i
      ⟨_,mem_sphere_zero_iff_norm.mpr he,hz.symm⟩
  have parts (x : Sph k) (hl : f x ∉ L) :
      ∃ i ∈ I, ∃ z : disk m, f x = cw.map m i z.val := by
    obtain ⟨n,hn,j,hj⟩ := mem_skeleton_iff.mp (hs x)
    rcases hn.eq_or_lt with he|he
    · have : n = m := ENat.natCast_inj.mp he
      subst n
      refine ⟨j,⟨_,⟨x,rfl⟩,hj⟩,?_⟩
      obtain ⟨z,hz,hz'⟩ := hj
      exact ⟨⟨z,ball_subset_closedBall hz⟩,hz'.symm⟩
    · exact False.elim (hl (mem_skeletonLT_iff.mpr ⟨n,he,j,hj⟩))
  have point (a : Cylinder k) : ∃ y : Y, (f a.2 ∈ L → y = f a.2) ∧
      ∀ (i : cw.cell m) (z : disk m), f a.2 = cw.map m i z.val → y = F i (a,z) := by
    by_cases hl : f a.2 ∈ L
    · refine ⟨f a.2,fun _ => rfl, fun i z hz => ?_⟩
      apply ((hF' i (a,z) hz).2.1 ?_).symm
      exact le_antisymm (mem_closedBall_zero_iff.mp z.property)
        (le_of_not_gt fun h => disjoint_left.mp
          (disjoint_skeletonLT_openCell (C := (univ : Set Y)) (j := i) le_rfl)
          hl ⟨z.val,mem_ball_zero_iff.mpr h,hz.symm⟩)
    obtain ⟨j,_,w,hw⟩ := parts a.2 hl
    refine ⟨F j (a,w),fun h => False.elim (hl h),fun i z hz => ?_⟩
    have hi := key _ _ _ hz hl
    have hj := key _ _ _ hw hl
    rw [cw.source_eq] at hi hj
    have e : i = j := sigma_mk_injective (eq_of_not_disjoint_openCell
      (C := (univ : Set Y)) (j := i) (i := j)
      (not_disjoint_iff.mpr ⟨_,⟨_,hi,hz.symm⟩,⟨_,hj,hw.symm⟩⟩))
    subst i
    have ez : w = z := Subtype.ext ((cw.map m j).injOn (key _ _ _ hw hl)
      (key _ _ _ hz hl) (hw.symm.trans hz))
    rw [ez]
  choose H hL hH using point
  refine ⟨H,?_,?_,?_,fun t x => hL (t,x),?_⟩
  · apply continuous_iff_isClosed.mpr
    intro B hB
    let C := fun i : cw.cell m => Incident (cw := cw) f i ∩ F i ⁻¹' B
    have heq : H ⁻¹' B = (fun a : Cylinder k => f a.2) ⁻¹' (L ∩ B) ∪
        ⋃ i ∈ I, Prod.fst '' C i := by
      ext a
      constructor
      · intro ha
        change H a ∈ B at ha
        by_cases hl : f a.2 ∈ L
        · rw [hL a hl] at ha
          exact Or.inl ⟨hl,ha⟩
        obtain ⟨i,hi,z,hz⟩ := parts a.2 hl
        rw [hH a i z hz] at ha
        exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,(a,z),⟨hz,ha⟩,rfl⟩)
      · rintro (ha|ha)
        · exact show H a ∈ B from (hL a ha.1).symm ▸ ha.2
        obtain ⟨i,_,⟨b,z⟩,⟨hz,hz'⟩,rfl⟩ := mem_iUnion₂.mp ha
        change H b ∈ B
        rw [hH b i z hz]
        exact hz'
    rw [heq]
    refine IsClosed.union (((skeletonLT (univ : Set Y) m).closed.inter hB).preimage
      (hf.comp continuous_snd)) (hI.isClosed_biUnion fun i _ => ?_)
    have hci : IsCompact (C i) :=
      ((hF i).preimage_isClosed_of_isClosed (incident_compact hf i).isClosed hB).isCompact
    exact (hci.image continuous_fst).isClosed
  · intro x
    by_cases hl : f x ∈ L
    · exact hL (0,x) hl
    obtain ⟨i,_,z,hz⟩ := parts x hl
    exact (hH _ i z hz).trans ((hF' i ((0,x),z) hz).2.2.1 rfl)
  · intro x
    by_cases hl : f x ∈ L
    · rw [hL (1,x) hl]; exact hl
    obtain ⟨i,_,z,hz⟩ := parts x hl
    rw [hH (1,x) i z hz]
    exact (hF' i ((1,x),z) hz).2.2.2 rfl
  · intro a
    by_cases hl : f a.2 ∈ L
    · exact Or.inl (hL a hl)
    obtain ⟨i,_,z,hz⟩ := parts a.2 hl
    rw [hH a i z hz]
    exact Or.inr ⟨i,⟨_,z.property,hz.symm⟩,(hF' i (a,z) hz).1⟩

end Lowering

open Topology.CWComplex
variable {G Y : Type} [Group G] [TopologicalSpace Y] [T2Space Y]
  {cw : CWComplex (univ : Set Y)} {r : G → Y → Y} {m : ℕ} {χ : G → ℝ} {h : Y → ℝ}

omit [T2Space Y] in
/-- The oscillation of an equivariant height on cells of any given dimension
has a single finite bound. Only finitely many characteristic maps, up to
translation, need be considered. -/
theorem cell_oscillation (hr : FiniteCellAction G cw r) (hh : Continuous h)
    (he : ∀ g y, h (r g y) = χ g + h y) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : cw.cell m) (x y : Y),
      x ∈ closedCell (C := (univ : Set Y)) m i →
      y ∈ closedCell (C := (univ : Set Y)) m i → h x - h y ≤ B := by
  obtain ⟨n,c,hc⟩ := hr.2.2.2.2.2.2 m
  let e := rangeFactorization c
  have hs : Surjective e := rangeFactorization_surjective
  let R := surjInv hs
  let S := ⋃ i : range c, closedCell (C := (univ : Set Y)) m (R i)
  have hS : IsCompact S := isCompact_iUnion fun _ => isCompact_closedCell
  obtain ⟨B,hB⟩ := ((hS.prod hS).image
    ((hh.comp continuous_fst).sub (hh.comp continuous_snd))).bddAbove
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  rintro i _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  obtain ⟨g,hg⟩ := hc (R (e i)) i (congrArg Subtype.val (surjInv_eq hs (e i)))
  change h (cw.map m i x) - h (cw.map m i y) ≤ _
  rw [← hg x hx,← hg y hy,he,he,add_sub_add_left_eq_sub]
  refine le_trans (hB ?_) (le_max_left _ _)
  exact ⟨(_, _), ⟨mem_iUnion.mpr ⟨e i, x, hx, rfl⟩, mem_iUnion.mpr ⟨e i, y, hy, rfl⟩⟩,rfl⟩

/-- Controlled cellular approximation. A sphere below the top dimension
can be lowered by a homotopy with a uniform height loss. -/
theorem sphere_lower (hd : ∀ i > m, IsEmpty (cw.cell i)) (hr : FiniteCellAction G cw r)
    (hh : Continuous h) (he : ∀ g y, h (r g y) = χ g + h y) :
    ∀ t : ℝ, ∃ u ≤ t, ∀ k : ℕ, k < m → ∀ f : Lowering.Sph k → Y,
      Continuous f → (∀ x, t ≤ h (f x)) →
      ∃ H : unitInterval × Lowering.Sph k → Y, Continuous H ∧ (∀ x, H (0,x) = f x) ∧
        (∀ x, H (1,x) ∈ skeletonLT (univ : Set Y) m) ∧ ∀ p, u ≤ h (H p) := by
  obtain ⟨B,hB,hb⟩ := cell_oscillation hr hh he m
  intro t
  refine ⟨t - B, sub_le_self _ hB, ?_⟩
  intro k hk f hf ht
  have hs (x) : f x ∈ skeleton (univ : Set Y) m := by
    have hx : f x ∈ (univ : Set Y) := trivial
    rw [← iUnion_openCell_eq_complex (C := (univ : Set Y))] at hx
    obtain ⟨n,i,hi⟩ := mem_iUnion₂.mp hx
    have hn : n ≤ m := le_of_not_gt fun hnm => (hd n hnm).false i
    exact mem_skeleton_iff.mpr ⟨n,ENat.natCast_le_natCast.mpr hn,i,hi⟩
  obtain ⟨H,hH,h0,h1,_,hmove⟩ := Lowering.lower cw hk hf hs
  refine ⟨H,hH,h0,h1,fun p => ?_⟩
  rcases hmove p with e|⟨i,hi,hj⟩
  · rw [e]
    exact (sub_le_self _ hB).trans (ht _)
  · linarith [hb i _ _ hi hj, ht p.2]

end Schesler
