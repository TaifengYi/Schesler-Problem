/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution

@[expose] public section


open Function Metric Topology Topology.CWComplex Set

namespace Schesler

noncomputable section

/-- A continuous nullhomotopy gives an extension to the closed disk. The map
from the cone is a quotient map by compactness. -/
theorem fills_disk {Z : Type} [TopologicalSpace Z] {m n : ℕ}
    (hz : Nonempty Z) (hf : Fills m (Set.univ : Set Z) Set.univ) (hn : n ≤ m)
    (f : ↥(sphere (0 : Fin n → ℝ) 1) → Z) (hc : Continuous f) :
    ∃ u : ↥(closedBall (0 : Fin n → ℝ) 1) → Z, Continuous u ∧
      ∀ x : ↥(sphere (0 : Fin n → ℝ) 1), u ⟨x.val, sphere_subset_closedBall x.property⟩ = f x := by
  cases n with
  | zero =>
    refine ⟨fun _ => Classical.choice hz, continuous_const, ?_⟩
    intro x
    have h := mem_sphere_zero_iff_norm.mp x.property
    rw [Subsingleton.elim x.val 0, norm_zero] at h
    exact (zero_ne_one h).elim
  | succ k =>
    obtain ⟨z,h,ch,h0,h1,_⟩ := hf k hn f hc (fun _ => mem_univ _)
    let S := ↥(sphere (0 : Fin (k+1) → ℝ) 1)
    let B := ↥(closedBall (0 : Fin (k+1) → ℝ) 1)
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
      · obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : Fin (k+1) → ℝ))).mpr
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
    refine ⟨U, (cq.isClosedMap.isQuotientMap cq sq).continuous_iff.mpr (eU.symm ▸ cH), ?_⟩
    intro x
    have e : q (1,x) = (⟨x.val, sphere_subset_closedBall x.property⟩ : B) :=
      Subtype.ext (one_smul ℝ x.val)
    rw [← e, show U (q (1,x)) = H (1,x) from congrFun eU (1,x)]
    change h (unitInterval.symm 1,x) = f x
    rw [unitInterval.symm_one,h0]

section Attach

variable {G Y Z : Type} [Group G] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] {cw : CWComplex (Set.univ : Set Y)}
  {r : G → Y → Y} {s : G → Z → Z} {m n : ℕ}

/-- The weak topology on a skeleton can be tested on the characteristic
disks. This also applies when there are infinitely many cells. -/
theorem continuousOn_skeletonLT {f : Y → Z}
    (h : ∀ k : ℕ, k < m → ∀ i : cw.cell k,
      Continuous (fun x : ↥(closedBall (0 : Fin k → ℝ) 1) => f (cw.map k i x))) :
    ContinuousOn f (skeletonLT (Set.univ : Set Y) (m : ℕ∞)) := by
  refine continuousOn_iff_isClosed.mpr fun t ht => ⟨f ⁻¹' t ∩ (skeletonLT (Set.univ : Set Y) (m : ℕ∞) : Set Y), ?_, by rw [inter_assoc, inter_self]⟩
  · apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
      (C := (Set.univ : Set Y)) (subset_univ _)
    intro k _ i
    by_cases hk : k < m
    · right
      have sub := (CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set Y)) k i).trans
        (CWComplex.skeletonLT_mono (show (k : ℕ∞) + 1 ≤ m by exact_mod_cast hk))
      rw [inter_assoc, inter_eq_self_of_subset_right sub]
      let b := fun x : ↥(closedBall (0 : Fin k → ℝ) 1) => cw.map k i x
      have cb : Continuous b := (cw.continuousOn k i).domRestrict
      have rb : range b = closedCell (C := (Set.univ : Set Y)) k i := by
        ext y
        exact ⟨fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩, fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,e⟩⟩
      rw [← rb, ← image_preimage_eq_inter_range]
      exact cb.isClosedMap _ (ht.preimage (h k hk i))
    · left
      exact Set.disjoint_of_subset_left inter_subset_right
        (CWComplex.disjoint_skeletonLT_openCell (ENat.natCast_le_natCast.mpr (not_lt.mp hk)))

/-- A cellular action preserving characteristic maps preserves every skeleton. -/
theorem cell_action_maps_skeleton (hr : FiniteCellAction G cw r) (g : G) (m : ℕ) :
    MapsTo (r g) (skeletonLT (Set.univ : Set Y) (m : ℕ∞))
      (skeletonLT (Set.univ : Set Y) (m : ℕ∞)) := by
  intro y hy
  obtain ⟨n,hn,i,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
  obtain ⟨j,hj⟩ := hr.2.2.2.2.2.1 g n i
  exact CWComplex.mem_skeletonLT_iff.mpr ⟨n,hn,j,x,hx,(hj _ (ball_subset_closedBall hx)).symm⟩

private def Carries (r : G → Y → Y) (g : G) (i j : cw.cell n) : Prop :=
  ∀ x ∈ closedBall 0 1, r g (cw.map n i x) = cw.map n j x

omit [T2Space Y] in
/-- Freeness on points forces uniqueness of a transporter of parametrized cells. -/
private theorem unique_carries (hr : FiniteCellAction G cw r) {g a : G} {i j : cw.cell n}
    (h : Carries (cw := cw) r g i j) (h' : Carries (cw := cw) r a i j) : g = a := by
  have e : g⁻¹ * a = 1 := by
    apply hr.2.2.2.1 _ (cw.map n i 0)
    rw [hr.2.1,h' _ (mem_closedBall_self zero_le_one), ← h _ (mem_closedBall_self zero_le_one),
      ← hr.2.1,inv_mul_cancel,hr.1]
  exact inv_mul_eq_one.mp e

omit [T2Space Y] in
/-- Choose orbit representatives and their transporters compatibly with the action. -/
private theorem choose_transport (hr : FiniteCellAction G cw r) (n : ℕ) :
    ∃ (a : cw.cell n → cw.cell n) (w : cw.cell n → G),
      (∀ i, Carries (cw := cw) r (w i) (a i) i) ∧
      ∀ (g : G) (i j : cw.cell n), Carries (cw := cw) r g i j →
        a j = a i ∧ w j = g * w i := by
  let R (i k : cw.cell n) := ∃ g, Carries (cw := cw) r g k i
  have ex (i : cw.cell n) : ∃ k, R i k := ⟨i,1,fun x _ => hr.1 _⟩
  let a (i : cw.cell n) : cw.cell n := Classical.choose (ex i)
  have ha (i : cw.cell n) : R i (a i) := Classical.choose_spec (ex i)
  choose w hw using ha
  refine ⟨a,w,hw,?_⟩
  intro g i j hij
  have same : R j = R i := by
    funext k
    apply propext
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨g⁻¹ * b,fun x hx => by
        rw [hr.2.1, hb x hx, ← hij x hx, ← hr.2.1, inv_mul_cancel, hr.1]⟩
    · rintro ⟨b,hb⟩
      exact ⟨g * b,fun x hx => by rw [hr.2.1,hb x hx,hij x hx]⟩
  have ea : a j = a i := by
    unfold a
    congr 1
  refine ⟨ea,unique_carries hr (hw j) ?_⟩
  intro x hx
  rw [ea,hr.2.1,hw i x hx,hij x hx]

omit [TopologicalSpace Z] in
/-- Disk maps whose boundary values already agree with the lower skeleton
determine a map on the next skeleton, with no choices on the attached cells. -/
theorem paste_skeleton (f : Y → Z)
    (v : cw.cell n → ↥(closedBall (0 : Fin n → ℝ) 1) → Z)
    (hv : ∀ i, ∀ x : ↥(sphere (0 : Fin n → ℝ) 1),
      v i ⟨x.val, sphere_subset_closedBall x.property⟩ = f (cw.map n i x)) :
    ∃ u : Y → Z, EqOn u f (skeletonLT (Set.univ : Set Y) (n : ℕ∞)) ∧
      ∀ i, ∀ x : ↥(closedBall (0 : Fin n → ℝ) 1), u (cw.map n i x) = v i x := by
  let B := ↥(closedBall (0 : Fin n → ℝ) 1)
  let A := (skeletonLT (Set.univ : Set Y) (n : ℕ∞) : Set Y)
  have step (y : Y) : ∃ z : Z, (y ∈ A → z = f y) ∧
      ∀ (i : cw.cell n) (x : B), cw.map n i x = y → z = v i x := by
    by_cases e : ∃ (i : cw.cell n) (x : B), x.val ∈ ball 0 1 ∧ cw.map n i x = y
    · obtain ⟨i,x,hx,rfl⟩ := e
      have hnot : cw.map n i x ∉ A := by
        intro hy
        exact disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell
          (C := (Set.univ : Set Y)) (j := i) le_rfl) hy ⟨x.val,hx,rfl⟩
      refine ⟨v i x,fun hy => (hnot hy).elim,?_⟩
      intro j w he
      have hw : w.val ∈ ball 0 1 := by
        by_contra no
        have h : w.val ∈ sphere 0 1 :=
          mem_sphere.mpr (le_antisymm (mem_closedBall.mp w.property) (not_lt.mp no))
        exact hnot (CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set Y))
          n j ⟨w.val,h,he⟩)
      have hji : j = i := by
        have eq := CWComplex.eq_of_not_disjoint_openCell (C := (Set.univ : Set Y))
          (i := i) (j := j) (fun h => disjoint_left.mp h
            ⟨w.val,hw,he⟩ ⟨x.val,hx,rfl⟩)
        exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2
      subst j
      have ewx : w = x := Subtype.ext <| (cw.map n i).injOn
        (by rwa [cw.source_eq]) (by rwa [cw.source_eq]) he
      rw [ewx]
    · refine ⟨f y, fun _ => rfl, ?_⟩
      intro i x he
      have no : x.val ∉ ball 0 1 := fun hx => e ⟨i,x,hx,he⟩
      have h : x.val ∈ sphere 0 1 :=
        mem_sphere.mpr (le_antisymm (mem_closedBall.mp x.property) (not_lt.mp no))
      rw [← he]
      exact (hv i ⟨x.val,h⟩).symm
  choose u hu using step
  exact ⟨u,fun y hy => (hu y).1 hy,fun i x => (hu _).2 i x rfl⟩

/-- Construct an equivariant section subject to a pointwise constraint, using
an extension across each disk relative to its boundary. The target action
only needs to be continuous element by element. -/
theorem cell_section (hr : FiniteCellAction G cw r) (_hs1 : ∀ z, s 1 z = z)
    (hsm : ∀ a b z, s (a*b) z = s a (s b z)) (hsc : ∀ a, Continuous (s a))
    (z0 : Nonempty Z) (P : Y → Z → Prop)
    (hp : ∀ g y z, P y z → P (r g y) (s g z))
    (he : ∀ (n : ℕ), n < m → ∀ i : cw.cell n, ∀ f : ↥(sphere (0 : Fin n → ℝ) 1) → Z,
      Continuous f → (∀ x : ↥(sphere (0 : Fin n → ℝ) 1), P (cw.map n i x) (f x)) →
      ∃ u : ↥(closedBall (0 : Fin n → ℝ) 1) → Z, Continuous u ∧
        (∀ x : ↥(sphere (0 : Fin n → ℝ) 1),
          u ⟨x.val, sphere_subset_closedBall x.property⟩ = f x) ∧
        ∀ x : ↥(closedBall (0 : Fin n → ℝ) 1), P (cw.map n i x) (u x)) :
    ∃ f : Y → Z, ContinuousOn f (skeletonLT (Set.univ : Set Y) (m : ℕ∞)) ∧
      (∀ g y, y ∈ skeletonLT (Set.univ : Set Y) (m : ℕ∞) → f (r g y) = s g (f y)) ∧
      ∀ y, y ∈ skeletonLT (Set.univ : Set Y) (m : ℕ∞) → P y (f y) := by
  induction m with
  | zero =>
    refine ⟨fun _ => Classical.choice z0, continuousOn_const, ?_, ?_⟩
    · intro g y hy
      obtain ⟨n,hn,_⟩ := CWComplex.mem_skeletonLT_iff.mp hy
      exact (Nat.not_lt_zero _ (ENat.natCast_lt_natCast.mp hn)).elim
    · intro y hy
      obtain ⟨n,hn,_⟩ := CWComplex.mem_skeletonLT_iff.mp hy
      exact (Nat.not_lt_zero _ (ENat.natCast_lt_natCast.mp hn)).elim
  | succ n ih =>
    obtain ⟨f,cf,ef,pf⟩ := ih (fun k hk => he k (Nat.lt_succ_of_lt hk))
    let S := ↥(sphere (0 : Fin n → ℝ) 1)
    let B := ↥(closedBall (0 : Fin n → ℝ) 1)
    have fr (i : cw.cell n) (x : S) : cw.map n i x ∈ skeletonLT (Set.univ : Set Y) (n : ℕ∞) :=
      CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set Y)) n i ⟨x.val,x.property,rfl⟩
    have ex (i : cw.cell n) := he n (Nat.lt_succ_self n) i (fun x => f (cw.map n i x))
      (cf.comp_continuous ((cw.continuousOn n i).comp_continuous continuous_subtypeVal
        (fun x : S => sphere_subset_closedBall x.property)) (fr i))
      (fun x => pf _ (fr i x))
    choose u cu eu pu using ex
    obtain ⟨a,w,hw,trans⟩ := choose_transport hr n
    let v (i : cw.cell n) (x : B) := s (w i) (u (a i) x)
    have cv (i : cw.cell n) : Continuous (v i) := (hsc _).comp (cu _)
    have ev (i : cw.cell n) (x : S) :
        v i ⟨x.val, sphere_subset_closedBall x.property⟩ = f (cw.map n i x) := by
      unfold v
      rw [eu (a i) x, ← hw i x (sphere_subset_closedBall x.property), ef _ _ (fr _ _)]
    have pv (i : cw.cell n) (x : B) : P (cw.map n i x) (v i x) := by
      rw [← hw i x x.property]
      exact hp _ _ _ (pu _ _)
    obtain ⟨F,hF,hv⟩ := paste_skeleton (cw := cw) f v ev
    have low (k : ℕ) (hk : k < n) (i : cw.cell k)
        (x : ↥(closedBall (0 : Fin k → ℝ) 1)) :
        cw.map k i x ∈ skeletonLT (Set.univ : Set Y) (n : ℕ∞) :=
      CWComplex.skeletonLT_mono (show (k : ℕ∞) + 1 ≤ n by exact_mod_cast hk)
        (CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set Y)) k i ⟨x.val,x.property,rfl⟩)
    refine ⟨F,continuousOn_skeletonLT (cw := cw) ?_,?_,?_⟩
    · intro k hk i
      rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with e | hkn
      · subst k
        simp_rw [hv i]
        exact cv _
      · have eq (x : ↥(closedBall (0 : Fin k → ℝ) 1)) := hF (low k hkn i x)
        simp_rw [eq]
        exact cf.comp_continuous (cw.continuousOn k i).domRestrict (low k hkn i)
    · intro g y hy
      obtain ⟨k,hk,i,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
      obtain ⟨j,hj⟩ := hr.2.2.2.2.2.1 g k i
      let b : ↥(closedBall (0 : Fin k → ℝ) 1) := ⟨x,ball_subset_closedBall hx⟩
      change F (r g (cw.map k i b)) = s g (F (cw.map k i b))
      rcases (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hk)).eq_or_lt with e | hkn
      · subst k
        obtain ⟨ha,hww⟩ := trans g i j hj
        rw [hj _ b.property, hv j b, hv i b]
        unfold v
        rw [ha,hww,hsm]
      · have hy' := low k hkn i b
        rw [hF (cell_action_maps_skeleton hr g n hy'), hF hy', ef g _ hy']
    · intro y hy
      obtain ⟨k,hk,i,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
      let b : ↥(closedBall (0 : Fin k → ℝ) 1) := ⟨x,ball_subset_closedBall hx⟩
      change P (cw.map k i b) (F (cw.map k i b))
      rcases (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hk)).eq_or_lt with e | hkn
      · subst k
        rw [hv i b]
        exact pv i b
      · have hy' := low k hkn i b
        rw [hF hy']
        exact pf _ hy'

theorem skeletonLT_top_of_dim (hd : ∀ i > m, IsEmpty (cw.cell i)) :
    (skeletonLT (Set.univ : Set Y) ((m+1 : ℕ) : ℕ∞) : Set Y) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  have hy : y ∈ ⋃ k, ⋃ i : cell (Set.univ : Set Y) k, openCell (C := (Set.univ : Set Y)) k i := by
    rw [CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set Y))]
    exact mem_univ _
  obtain ⟨k,hk⟩ := mem_iUnion.mp hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hk
  have le : k ≤ m := le_of_not_gt fun h => (hd k h).false i
  exact CWComplex.mem_skeletonLT_iff.mpr
    ⟨k,ENat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le le),i,hi⟩

/-- Equivariant comparison maps from a free cellular action of dimension
at most m to any nonempty target in which spheres of dimension < m fill. -/
theorem cell_maps (hr : FiniteCellAction G cw r) (hd : ∀ i > m, IsEmpty (cw.cell i))
    (hs1 : ∀ z, s 1 z = z) (hsm : ∀ a b z, s (a*b) z = s a (s b z))
    (hsc : ∀ a, Continuous (s a)) (hz : Nonempty Z)
    (hf : Fills m (Set.univ : Set Z) Set.univ) :
    ∃ f : Y → Z, Continuous f ∧ ∀ g y, f (r g y) = s g (f y) := by
  have ext := cell_section (m := m+1) hr hs1 hsm hsc hz (fun _ _ => True)
    (fun _ _ _ _ => trivial) (fun n hn _ f cf _ => by
      obtain ⟨u,cu,eu⟩ := fills_disk hz hf (Nat.lt_succ_iff.mp hn) f cf
      exact ⟨u,cu,eu,fun _ => trivial⟩)
  obtain ⟨f,cf,ef,_⟩ := ext
  rw [skeletonLT_top_of_dim hd] at cf
  exact ⟨f,continuousOn_univ.mp cf,fun g y => ef g y (by
    change y ∈ (skeletonLT (Set.univ : Set Y) ((m+1 : ℕ) : ℕ∞) : Set Y)
    rw [skeletonLT_top_of_dim hd]
    exact mem_univ _)⟩

/-- The required height function exists for each character on every
finite-dimensional free cellular model. -/
theorem equivariant_height (hr : FiniteCellAction G cw r) (hd : ∀ i > m, IsEmpty (cw.cell i))
    {χ : G → ℝ} (hc : RealCharacter G χ) :
    ∃ h : Y → ℝ, Continuous h ∧ ∀ g y, h (r g y) = χ g + h y := by
  apply cell_maps (s := fun g t => χ g + t) hr hd
  · intro z
    have e := hc.1 1 1
    rw [one_mul] at e
    exact add_eq_right.mpr (by linarith)
  · intro a b z
    rw [hc.1,add_assoc]
  · intro a
    exact continuous_const.add continuous_id
  · exact ⟨0⟩
  · intro k _ f cf _
    refine ⟨0,fun p => (1 - (p.1 : ℝ)) * f p.2,
      (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (cf.comp continuous_snd), ?_, ?_, fun _ => mem_univ _⟩
    · intro x
      simp
    · intro x
      simp

end Attach

end
end Schesler
