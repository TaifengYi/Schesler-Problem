/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaTransfer
public import CellMaps

@[expose] public section


open Function Topology Metric

namespace Schesler
noncomputable section

namespace Prism

abbrev Disk (n : ℕ) := ↥(closedBall (0 : Fin n → ℝ) 1)
abbrev Rim (n : ℕ) := ↥(sphere (0 : Fin n → ℝ) 1)
variable {n : ℕ}

/-- Time as a rescaled first coordinate. -/
def time (x : Disk (n+1)) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((x.val 0 + 1) / 2)

def base (x : Disk (n+1)) : Disk n :=
  ⟨fun i => x.val i.succ, mem_closedBall_zero_iff.mpr <|
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (norm_le_pi_norm x.val i.succ).trans (mem_closedBall_zero_iff.mp x.property)⟩

def pack (p : Disk n × unitInterval) : Disk (n+1) :=
  ⟨Fin.cons (α := fun _ => ℝ) (2 * (p.2 : ℝ) - 1) p.1.val,
    mem_closedBall_zero_iff.mpr <| (pi_norm_le_iff_of_nonneg zero_le_one).mpr <| by
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [p.2.property.1,p.2.property.2]
      | succ j =>
        rw [Fin.cons_succ]
        exact (norm_le_pi_norm p.1.val j).trans (mem_closedBall_zero_iff.mp p.1.property)⟩

theorem continuous_time : Continuous (@time n) :=
  continuous_projIcc.comp ((((continuous_apply 0).comp continuous_subtypeVal).add
    continuous_const).div_const _)

theorem continuous_base : Continuous (@base n) :=
  (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtypeVal).subtype_mk _

theorem continuous_pack : Continuous (@pack n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub continuous_const
  | succ j => exact (continuous_apply j).comp (continuous_subtypeVal.comp continuous_fst)

theorem base_pack (p : Disk n × unitInterval) : base (pack p) = p.1 :=
  Subtype.ext <| funext fun _ => rfl

theorem time_pack (p : Disk n × unitInterval) : time (pack p) = p.2 := by
  change Set.projIcc 0 1 zero_le_one ((2 * (p.2 : ℝ) - 1 + 1) / 2) = p.2
  rw [show (2 * (p.2 : ℝ) - 1 + 1) / 2 = (p.2 : ℝ) by ring]
  exact Set.projIcc_of_mem _ p.2.property

def inc (x : Rim n) : Disk n := ⟨x.val,sphere_subset_closedBall x.property⟩

theorem continuous_inc : Continuous (@inc n) := continuous_subtypeVal.subtype_mk _

theorem rim_cases (x : Rim (n+1)) :
    (base (inc x)).val ∈ sphere (0 : Fin n → ℝ) 1 ∨
    time (inc x) = 0 ∨ time (inc x) = 1 := by
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have hb := mem_closedBall_zero_iff.mp (base (inc x)).property
  have hl := (norm_le_pi_norm x.val 0).trans hx.le
  by_cases hs : ‖(base (inc x)).val‖ = 1
  · exact Or.inl (mem_sphere_zero_iff_norm.mpr hs)
  right
  have e : ‖x.val 0‖ = 1 := by
    by_contra hne
    have h : ‖x.val‖ < 1 := by
      apply (pi_norm_lt_iff zero_lt_one).mpr
      intro i
      cases i using Fin.cases with
      | zero => exact lt_of_le_of_ne hl hne
      | succ j => exact (norm_le_pi_norm (base (inc x)).val j).trans_lt (lt_of_le_of_ne hb hs)
    exact h.ne hx
  rw [Real.norm_eq_abs, abs_eq zero_le_one] at e
  change Set.projIcc 0 1 zero_le_one ((x.val 0 + 1) / 2) = 0 ∨
    Set.projIcc 0 1 zero_le_one ((x.val 0 + 1) / 2) = 1
  rcases e with h|h
  · right
    rw [h,show ((1 : ℝ)+1)/2 = 1 by ring]
    exact Set.projIcc_of_mem _ (1 : unitInterval).property
  · left
    rw [h,show ((-1 : ℝ)+1)/2 = 0 by ring]
    exact Set.projIcc_of_mem _ (0 : unitInterval).property

theorem pack_cap (x : Disk n) (t : unitInterval) (ht : t = 0 ∨ t = 1) :
    (pack (x,t)).val ∈ sphere (0 : Fin (n+1) → ℝ) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  refine le_antisymm (mem_closedBall_zero_iff.mp (pack (x,t)).property)
    (le_trans ?_ (norm_le_pi_norm _ 0))
  change 1 ≤ ‖2 * (t : ℝ) - 1‖
  rcases ht with rfl|rfl
  · change 1 ≤ ‖(2 : ℝ) * 0 - 1‖
    simp
  · change 1 ≤ ‖(2 : ℝ) * 1 - 1‖
    rw [mul_one, show (2 : ℝ) - 1 = 1 by ring, norm_one]

theorem pack_side (x : Rim n) (t : unitInterval) :
    (pack (inc x,t)).val ∈ sphere (0 : Fin (n+1) → ℝ) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  refine le_antisymm (mem_closedBall_zero_iff.mp (pack (inc x,t)).property)
    (le_of_not_gt fun h => ?_)
  have h' : ‖x.val‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i =>
    (pi_norm_lt_iff zero_lt_one).mp h i.succ
  exact h'.ne (mem_sphere_zero_iff_norm.mp x.property)

variable {Z : Type} [TopologicalSpace Z]

/-- The three closed pieces of the boundary of the prism carry compatible maps. -/
theorem boundary (a b : Disk n → Z) (ca : Continuous a) (cb : Continuous b)
    (f : Rim n → C(unitInterval, Z)) (cf : Continuous f)
    (he : ∀ x, f x 0 = a (inc x) ∧ f x 1 = b (inc x)) :
    ∃ F : Rim (n+1) → Z, Continuous F ∧
      (∀ x : Rim (n+1), time (inc x) = 0 → F x = a (base (inc x))) ∧
      (∀ x : Rim (n+1), time (inc x) = 1 → F x = b (base (inc x))) ∧
      ∀ (x : Rim (n+1)) (h : (base (inc x)).val ∈ sphere (0 : Fin n → ℝ) 1),
        F x = f ⟨(base (inc x)).val, h⟩ (time (inc x)) := by
  classical
  let t := @time n ∘ inc
  let d := @base n ∘ inc
  have ct : Continuous t := continuous_time.comp continuous_inc
  have cd : Continuous d := continuous_base.comp continuous_inc
  let S := {x | (d x).val ∈ sphere (0 : Fin n → ℝ) 1}
  let A := {x | t x = 0}
  let B := {x | t x = 1}
  let F : Rim (n+1) → Z := fun x => if h : x ∈ S then f ⟨(d x).val,h⟩ (t x)
    else if t x = 0 then a (d x) else b (d x)
  have fa (x) (hx : t x = 0) : F x = a (d x) := by
    dsimp only [F]
    split
    next h => rw [hx]; exact (he ⟨(d x).val,h⟩).1
    next => rfl
  have fb (x) (hx : t x = 1) : F x = b (d x) := by
    dsimp only [F]
    split
    next h => rw [hx]; exact (he ⟨(d x).val,h⟩).2
    next => rw [ite_eq_right (show t x ≠ 0 by rw [hx]; exact one_ne_zero)]
  have fs (x) (h : x ∈ S) : F x = f ⟨(d x).val,h⟩ (t x) := dite_eq_left h
  refine ⟨F,?_,fa,fb,fs⟩
  have cA : ContinuousOn F A := (ca.comp cd).continuousOn.congr fun x hx => fa x hx
  have cB : ContinuousOn F B := (cb.comp cd).continuousOn.congr fun x hx => fb x hx
  have cS : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let tail (x : S) : Rim n := ⟨(d x.val).val,x.property⟩
    have cd' : Continuous tail :=
      (continuous_subtypeVal.comp (cd.comp continuous_subtypeVal)).subtype_mk _
    exact ((cf.comp cd').eval (ct.comp continuous_subtypeVal)).congr fun x =>
      (fs x.val x.property).symm
  have hs : IsClosed S := isClosed_sphere.preimage (continuous_subtypeVal.comp cd)
  have ha : IsClosed A := isClosed_eq ct continuous_const
  have hb : IsClosed B := isClosed_eq ct continuous_const
  exact continuousOn_univ.mp ((cS.union_of_isClosed (cA.union_of_isClosed cB ha hb)
    hs (ha.union hb)).mono (fun x _ => rim_cases x))

/-- Fill a family of paths on the boundary of a disk with specified endpoint maps.
The filling uses one more dimension than the cell itself. -/
theorem paths {m : ℕ} (hz : Nonempty Z) (hf : Fills m (Set.univ : Set Z) Set.univ)
    (hn : n < m) (a b : Disk n → Z) (ca : Continuous a) (cb : Continuous b)
    (f : Rim n → C(unitInterval, Z)) (cf : Continuous f)
    (he : ∀ x, f x 0 = a (inc x) ∧ f x 1 = b (inc x)) :
    ∃ u : Disk n → C(unitInterval, Z), Continuous u ∧ (∀ x, u (inc x) = f x) ∧
      ∀ x, u x 0 = a x ∧ u x 1 = b x := by
  obtain ⟨F,cF,h0,h1,hs⟩ := boundary a b ca cb f cf he
  obtain ⟨U,cU,hU⟩ := fills_disk hz hf hn F cF
  let u : C(Disk n × unitInterval, Z) := ⟨U ∘ pack, cU.comp continuous_pack⟩
  have eq (p : Disk n × unitInterval)
      (h : (pack p).val ∈ sphere (0 : Fin (n+1) → ℝ) 1) :
      u p = F ⟨(pack p).val,h⟩ := hU ⟨(pack p).val,h⟩
  refine ⟨u.curry,u.curry.continuous,?_,fun x => ⟨?_,?_⟩⟩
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

variable {J K Y Z : Type} [Group J] [Group K] [TopologicalSpace Y] [TopologicalSpace Z]
    {cw : CWComplex (Set.univ : Set Y)} {r : K → Y → Y} {m : ℕ} {χ : K → ℝ}

/-- On a cocompact bounded-dimensional model, two height functions for the
same character differ by a bounded amount. Applied here to pullbacks. -/
theorem FiniteCellAction.height_lag (hr : FiniteCellAction K cw r)
    (hd : ∀ i > m, IsEmpty (cw.cell i)) {h k : Y → ℝ}
    (ch : Continuous h) (ck : Continuous k)
    (eh : ∀ g y, h (r g y) = χ g + h y)
    (ek : ∀ g y, k (r g y) = χ g + k y) :
    ∃ c : ℝ, ∀ y, c + h y ≤ k y := by
  obtain ⟨S,hS,reps⟩ := hr.compact_reps hd
  obtain ⟨c,hc⟩ := (hS.image (ck.sub ch)).bddBelow
  refine ⟨c,fun y => ?_⟩
  obtain ⟨g,x,hx,rfl⟩ := reps y
  have hs : c ≤ k x - h x := hc ⟨x,hx,rfl⟩
  rw [eh,ek]
  linarith

/-- The height loss of an equivariant homotopy on a closed invariant subset is
uniform, including the whole time interval. -/
theorem FiniteCellAction.homotopy_lag (hr : FiniteCellAction K cw r)
    (hd : ∀ i > m, IsEmpty (cw.cell i)) {h : Y → ℝ}
    (ch : Continuous h) (eh : ∀ g y, h (r g y) = χ g + h y)
    {A : Set Y} (hc : IsClosed A) (ht : ∀ g, Set.MapsTo (r g) A A)
    {H : Y → C(unitInterval, Y)} (cH : ContinuousOn H A)
    (eH : ∀ g y, y ∈ A → ∀ t, H (r g y) t = r g (H y t)) :
    ∃ c : ℝ, ∀ y ∈ A, ∀ t, c + h y ≤ h (H y t) := by
  obtain ⟨S,hS,reps⟩ := hr.compact_reps hd
  let T := (S ∩ A) ×ˢ (Set.univ : Set unitInterval)
  have hT : IsCompact T := (hS.inter_right hc).prod isCompact_univ
  have ha : ContinuousOn (fun p : Y × unitInterval => H p.1 p.2) T :=
    (cH.comp (continuous_fst.continuousOn (s := T)) fun _ hp => hp.1.2).eval continuous_snd.continuousOn
  let D (p : Y × unitInterval) := h (H p.1 p.2) - h p.1
  have cD : ContinuousOn D T :=
    (ch.comp_continuousOn ha).sub (ch.comp continuous_fst).continuousOn
  obtain ⟨c,hc'⟩ := (hT.image_of_continuousOn cD).bddBelow
  refine ⟨c,fun y hy t => ?_⟩
  obtain ⟨g,x,hx,rfl⟩ := reps y
  have hxa : x ∈ A := by
    have h' := ht g⁻¹ hy
    rwa [← hr.2.1, inv_mul_cancel, hr.1] at h'
  have hs : c ≤ h (H x t) - h x := hc' ⟨(x,t), ⟨⟨hx,hxa⟩,Set.mem_univ _⟩,rfl⟩
  rw [eH _ _ hxa,eh,eh]
  linarith

/-- Two consecutive homotopies with a common lower height bound concatenate
with the same bound. -/
theorem join_controlled {X : Type} [TopologicalSpace X] {h : Y → ℝ} {u : ℝ}
    (F G : unitInterval × X → Y) (cF : Continuous F) (cG : Continuous G)
    (eq : ∀ x, F (1,x) = G (0,x))
    (hf : ∀ p, u ≤ h (F p)) (hg : ∀ p, u ≤ h (G p)) :
    ∃ H : unitInterval × X → Y, Continuous H ∧ (∀ x, H (0,x) = F (0,x)) ∧
      (∀ x, H (1,x) = G (1,x)) ∧ ∀ p, u ≤ h (H p) := by
  let f : C(X,Y) := ⟨fun x => F (0,x), cF.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(X,Y) := ⟨fun x => F (1,x), cF.comp (continuous_const.prodMk continuous_id)⟩
  let k : C(X,Y) := ⟨fun x => G (1,x), cG.comp (continuous_const.prodMk continuous_id)⟩
  let a : f.Homotopy g := ⟨⟨F,cF⟩,fun _ => rfl,fun _ => rfl⟩
  let b : g.Homotopy k := ⟨⟨G,cG⟩,fun x => (eq x).symm,fun _ => rfl⟩
  refine ⟨a.trans b,(a.trans b).continuous,(a.trans b).apply_zero,(a.trans b).apply_one,?_⟩
  intro p
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hf _
  · exact hg _

open Topology.CWComplex

variable [T2Space Y]

/-- Any two equivariant maps to an (m−1)-connected target are equivariantly
homotopic on the (m−1)-skeleton. There is no homotopy assumption on top cells. -/
theorem cell_homotopy {s : K → Z → Z} (hr : FiniteCellAction K cw r)
    (hs1 : ∀ z, s 1 z = z) (hsm : ∀ a b z, s (a*b) z = s a (s b z))
    (hsc : ∀ a, Continuous (s a)) (hz : Nonempty Z)
    (hf : Fills m (Set.univ : Set Z) Set.univ)
    {a b : Y → Z} (ca : Continuous a) (cb : Continuous b)
    (ea : ∀ g y, a (r g y) = s g (a y)) (eb : ∀ g y, b (r g y) = s g (b y)) :
    ∃ H : Y → C(unitInterval, Z), ContinuousOn H (skeletonLT (Set.univ : Set Y) (m : ℕ∞)) ∧
      (∀ g y, y ∈ skeletonLT (Set.univ : Set Y) (m : ℕ∞) → ∀ t, H (r g y) t = s g (H y t)) ∧
      ∀ y, y ∈ skeletonLT (Set.univ : Set Y) (m : ℕ∞) → H y 0 = a y ∧ H y 1 = b y := by
  let S (g : K) : C(Z,Z) := ⟨s g,hsc g⟩
  let v (g : K) : C(unitInterval,Z) → C(unitInterval,Z) := (S g).comp
  have h1 (z) : v 1 z = z := ContinuousMap.ext fun t => hs1 (z t)
  have hm (g k z) : v (g*k) z = v g (v k z) := ContinuousMap.ext fun t => hsm g k (z t)
  have hc (g) : Continuous (v g) := ContinuousMap.continuous_postcomp (S g)
  let P (y : Y) (z : C(unitInterval,Z)) := z 0 = a y ∧ z 1 = b y
  have hp (g y z) (h : P y z) : P (r g y) (v g z) :=
    ⟨(congrArg (s g) h.1).trans (ea g y).symm,(congrArg (s g) h.2).trans (eb g y).symm⟩
  have h := cell_section (m := m) hr h1 hm hc ⟨ContinuousMap.const _ (Classical.choice hz)⟩
    P hp (fun n hn i f cf he => by
      let d : Prism.Disk n → Y := fun x => cw.map n i x
      have cd : Continuous d := (cw.continuousOn n i).domRestrict
      exact Prism.paths hz hf hn (a ∘ d) (b ∘ d) (ca.comp cd) (cb.comp cd) f cf he)
  obtain ⟨H,cH,eH,hH⟩ := h
  exact ⟨H,cH,fun g y hy t => congrArg (fun p : C(unitInterval,Z) => p t) (eH g y hy),hH⟩

/-- Controlled deformation of sphere maps to the lower skeleton. -/
def LowerSpheres (cw : CWComplex (Set.univ : Set Y)) (m : ℕ) (h : Y → ℝ) : Prop :=
  ∀ t : ℝ, ∃ u ≤ t, ∀ k : ℕ, k < m →
    ∀ f : ↥(sphere (0 : Fin (k+1) → ℝ) 1) → Y, Continuous f → (∀ x, t ≤ h (f x)) →
      ∃ H : unitInterval × ↥(sphere (0 : Fin (k+1) → ℝ) 1) → Y, Continuous H ∧
        (∀ x, H (0,x) = f x) ∧
        (∀ x, H (1,x) ∈ skeletonLT (Set.univ : Set Y) (m : ℕ∞)) ∧ ∀ p, u ≤ h (H p)

/-- Controlled fillings only depend on the character. Deform each tested sphere
into the lower skeleton, compare there with a round trip to the other model,
and pull back a controlled filling. The constants do not depend on the sphere. -/
theorem controlled_transfer {cw' : CWComplex (Set.univ : Set Z)} [T2Space Z]
    {s : K → Z → Z} {h : Y → ℝ} {k : Z → ℝ}
    (hr : FiniteCellAction K cw r) (dr : ∀ i > m, IsEmpty (cw.cell i))
    (ny : Nonempty Y) (fy : Fills m (Set.univ : Set Y) Set.univ)
    (ch : Continuous h) (eh : ∀ g y, h (r g y) = χ g + h y)
    (hs : FiniteCellAction K cw' s) (ds : ∀ i > m, IsEmpty (cw'.cell i))
    (nz : Nonempty Z) (fz : Fills m (Set.univ : Set Z) Set.univ)
    (ck : Continuous k) (ek : ∀ g z, k (s g z) = χ g + k z)
    (lower : LowerSpheres cw m h)
    (control : ∀ t : ℝ, ∃ u ≤ t, Fills m {z | t ≤ k z} {z | u ≤ k z}) :
    ∀ t : ℝ, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y} := by
  obtain ⟨a,ca,ea⟩ := cell_maps hr dr hs.1 hs.2.1 hs.2.2.1 nz fz
  obtain ⟨b,cb,eb⟩ := cell_maps hs ds hr.1 hr.2.1 hr.2.2.1 ny fy
  obtain ⟨H,cH,eH,hH⟩ := cell_homotopy hr hr.1 hr.2.1 hr.2.2.1 ny fy
    continuous_id (cb.comp ca) (fun _ _ => rfl) (fun g y => by simp only [comp_apply,ea,eb])
  obtain ⟨A,hA⟩ := hr.height_lag dr ch (ck.comp ca) eh
    (fun g y => by simp only [comp_apply,ea,ek])
  obtain ⟨B,hB⟩ := hs.height_lag ds ck (ch.comp cb) ek
    (fun g z => by simp only [comp_apply,eb,eh])
  obtain ⟨C,hC⟩ := hr.homotopy_lag dr ch eh (skeletonLT (Set.univ : Set Y) (m : ℕ∞)).closed
    (fun g => cell_action_maps_skeleton hr g m) cH eH
  intro t
  obtain ⟨v,hv,low⟩ := lower t
  obtain ⟨w,_,hw⟩ := control (A+v)
  let u := min v (min (C+v) (B+w))
  have uv : u ≤ v := min_le_left _ _
  have uc : u ≤ C+v := (min_le_right _ _).trans (min_le_left _ _)
  have ub : u ≤ B+w := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u,uv.trans hv,fun n hn f cf hf => ?_⟩
  obtain ⟨F,cF,f0,f1,fv⟩ := low n hn f cf hf
  let X := Prism.Rim (n+1)
  let p : X → Y := fun x => F (1,x)
  have cp : Continuous p := cF.comp (continuous_const.prodMk continuous_id)
  have hvp (x) : v ≤ h (p x) := fv (1,x)
  have cHp : Continuous (H ∘ p) := cH.comp_continuous cp f1
  let G : unitInterval × X → Y := fun x => H (p x.2) x.1
  have cG : Continuous G := (cHp.comp continuous_snd).eval continuous_fst
  have hG (x) : u ≤ h (G x) :=
    uc.trans ((add_le_add_right (hvp x.2) C).trans (hC _ (f1 x.2) x.1))
  obtain ⟨z,T,cT,t0,t1,tw⟩ := hw n hn (a ∘ p) (ca.comp cp) (fun x =>
    (add_le_add_right (hvp x) A).trans (hA (p x)))
  have hT (x) : u ≤ h (b (T x)) :=
    ub.trans ((add_le_add_right (show w ≤ k (T x) from tw x) B).trans (hB (T x)))
  obtain ⟨V,cV,v0,v1,vu⟩ := join_controlled (h := h) F G cF cG
    (fun x => (hH _ (f1 x)).1.symm) (fun x => uv.trans (fv x)) hG
  obtain ⟨W,cW,w0,w1,wu⟩ := join_controlled (h := h) V (b ∘ T) cV (cb.comp cT)
    (fun x => (v1 x).trans (((hH _ (f1 x)).2).trans (congrArg b (t0 x).symm))) vu hT
  exact ⟨b z,W,cW,fun x => (w0 x).trans ((v0 x).trans (f0 x)),
    fun x => (w1 x).trans (congrArg b (t1 x)),wu⟩

/-- Given a suitable ambient model, the restricted witness promotes to that model
by the comparison of controlled fillings. No comparison maps are additional inputs. -/
theorem InSigma.ascend_on (ι : J →* K) (hinj : Injective ι) (hi : ι.range.index ≠ 0)
    (hc : RealCharacter K χ) (hj : InSigma J (fun j => χ (ι j)) m)
    (hr : FiniteCellAction K cw r) (hd : ∀ i > m, IsEmpty (cw.cell i))
    (ny : Nonempty Y) (fy : Fills m (Set.univ : Set Y) Set.univ)
    (lower : ∀ h : Y → ℝ, Continuous h → (∀ g y, h (r g y) = χ g + h y) →
      LowerSpheres cw m h) : InSigma K χ m := by
  refine ⟨hc,?_⟩
  rcases hj.2 with hz|⟨Z,tZ,t2,cw',s,k,nz,ds,fz,hs,ck,ek,control⟩
  · exact Or.inl hz
  obtain ⟨h,ch,eh⟩ := equivariant_height hr hd hc
  exact Or.inr ⟨Y,inferInstance,inferInstance,cw,r,h,ny,hd,fy,hr,ch,eh,
    controlled_transfer (χ := fun j => χ (ι j)) (hr.restrict ι hinj hi) hd ny fy
      ch (fun j => eh (ι j)) hs ds nz fz ck ek (lower h ch eh) control⟩

/-- The model part of the geometric criterion, independent of any character. -/
def FiniteSigmaModel (K : Type) [Group K] (m : ℕ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (cw : CWComplex (Set.univ : Set Y)) (r : K → Y → Y),
      Nonempty Y ∧ (∀ i > m, IsEmpty (cw.cell i)) ∧
      Fills m (Set.univ : Set Y) Set.univ ∧ FiniteCellAction K cw r

theorem sigma_index_of_models
    (models : ∀ (K : Type) [Group K] (m : ℕ), 0 < m → AllF K → FiniteSigmaModel K m)
    (lower : ∀ (K Y : Type) [Group K] [TopologicalSpace Y] [T2Space Y]
      (cw : CWComplex (Set.univ : Set Y)) (r : K → Y → Y) (m : ℕ) (χ : K → ℝ) (h : Y → ℝ),
      (∀ i > m, IsEmpty (cw.cell i)) → FiniteCellAction K cw r → Continuous h →
      (∀ g y, h (r g y) = χ g + h y) → LowerSpheres cw m h) :
    Circle.SigmaIndexInput := by
  intro J K _ _ ι hinj hi hK χ hc m hj
  by_cases hz : m = 0
  · exact ⟨hc,Or.inl hz⟩
  obtain ⟨Y,tY,t2,cw,r,ny,hd,fy,hr⟩ := models K m (Nat.pos_of_ne_zero hz) hK
  exact InSigma.ascend_on ι hinj hi hc hj hr hd ny fy
    (fun h => lower K Y cw r m χ h hd hr)

end
end Schesler
