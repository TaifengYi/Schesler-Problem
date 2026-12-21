/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import ProductBase
public import ComparisonMaps
public import DiskPair

@[expose] public section


open Function Topology Topology.CWComplex Metric Set
namespace Schesler.Compress
noncomputable section
open Prism

variable {Z X H : Type} [TopologicalSpace Z] [T2Space Z] [TopologicalSpace X] [Group H]
    {e : CWComplex (univ : Set Z)} {B : ChartAction H e} {k j n : ℕ} {r : H → X → X}
    {a : Z → Rim j → X}

private structure Filled (B : ChartAction H e) (k : ℕ) (r : H → X → X)
    (a : Z → Rim j → X) (b : Z → C(Disk j,X)) : Prop where
  cont : ContinuousOn b (sk e k)
  equiv : ∀ g z, z ∈ sk e k → ∀ x, b (B.run g z) x = r g (b z x)
  edge : ∀ z ∈ sk e k, ∀ x, b z (inc x) = a z x

private theorem Filled.valid {b : Z → C(Disk j,X)} (h : Filled B k r a b) :
    Valid e B k r (fun z x => b z x) :=
  ⟨(h.cont.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (sk e k ×ˢ (univ : Set (Disk j))) (sk e k) from fun _ hx => hx.1)).eval
    continuous_snd.continuousOn,h.equiv⟩

private theorem disk_low {l : ℕ} (hle : l < k) (i : e.cell l) (x : Disk l) :
    e.map l i x ∈ sk e k :=
  CWComplex.skeletonLT_mono (show (l : ℕ∞) + 1 ≤ k by exact_mod_cast hle)
    (CWComplex.closedCell_subset_skeletonLT (C := (univ : Set Z)) l i ⟨x.val,x.property,rfl⟩)

private theorem rim_low (i : e.cell k) (x : Rim k) : e.map k i x ∈ sk e k :=
  CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set Z)) k i ⟨x.val,x.property,rfl⟩

private theorem Valid.monoSk {l : ℕ} (h : Valid e B k r a) (hle : l ≤ k) : Valid e B l r a := by
  have hs : sk e l ⊆ sk e k := CWComplex.skeletonLT_mono (ENat.natCast_le_natCast.mpr hle)
  exact ⟨h.1.mono (fun _ hx => ⟨hs hx.1,hx.2⟩),fun g z hz => h.2 g z (hs hz)⟩

omit [T2Space Z] in
private theorem finite_reps {α : e.cell k → e.cell k} {w : e.cell k → H}
    (trans : ∀ g i j, B.Carries g i j → α j = α i ∧ w j = g*w i)
    (h : B.finiteOrbits k) : Finite (range α) := by
  obtain ⟨l,c,hc⟩ := h
  apply Finite.of_injective (fun x : range α => c x.property.choose)
  intro i j he
  obtain ⟨g,hg⟩ := hc _ _ he
  exact Subtype.ext (i.property.choose_spec.symm.trans
    (((trans g _ _ hg).1.symm).trans j.property.choose_spec))


/-- Extend across a single cell dimension, recording one obstruction
sphere per orbit. These maps are chosen before the target W is given. -/
private theorem layer (hf : ∀ g x, B.run g x = x → g = 1) (ha : Valid e B (k+1) r a)
    {b : Z → C(Disk j,X)} (hb : Filled B k r a b) :
    ∃ (I : Type) (_ : B.finiteOrbits k → Finite I) (f : I → Rim (k+j) → X),
      (∀ i, Continuous (f i)) ∧
      ∀ (W : Type) [TopologicalSpace W] (u : H → W → W), (∀ g h x, u (g*h) x = u g (u h x)) →
        (∀ g, Continuous (u g)) → ∀ i : X → W, Continuous i →
        (∀ g x, i (r g x) = u g (i x)) →
        (∀ z, ∃ v : Disk (k+j) → W, Continuous v ∧ ∀ x : Rim (k+j), v (inc x) = i (f z x)) →
        ∃ p : Z → C(Disk j,W), Filled B (k+1) u (fun z x => i (a z x)) p ∧
          ∀ z ∈ sk e k, ∀ x, p z x = i (b z x) := by
  let d (t : e.cell k) (x : Disk k) := e.map k t x
  have cd (t) : Continuous (d t) := (e.continuousOn _ _).domRestrict
  let d' (t) := d t ∘ inc
  have cd' (t) : Continuous (d' t) := (cd t).comp continuous_inc
  let A (t : e.cell k) (x : Disk k) := a (d t x)
  let Cb (t : e.cell k) (x : Rim k) (y : Disk j) := b (d' t x) y
  have ca (t) : Continuous (fun z : Disk k × Rim j => A t z.1 z.2) :=
    ha.1.comp_continuous (((cd t).comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨disk_low (e:=e) (Nat.lt_succ_self k) t z.1,mem_univ _⟩)
  have cb (t) : Continuous (fun z : Rim k × Disk j => Cb t z.1 z.2) :=
    ((hb.cont.comp_continuous (cd' t) (fun x => rim_low (e:=e) t x)).comp
      continuous_fst).eval continuous_snd
  choose F cF fill using fun t : e.cell k => disk_pair (A t) (Cb t) (ca t) (cb t)
    (fun x y => (hb.edge _ (rim_low (e:=e) t x) y).symm)
  obtain ⟨α,w,hw,trans⟩ := B.transport hf k
  refine ⟨range α,finite_reps (B:=B) trans,fun z => F z.val,fun z => cF z.val,?_⟩
  intro W _ u mu cu i ci ei fills
  have lift (t : range α) :
      ∃ v : Disk k → C(Disk j,W), Continuous v ∧
        (∀ x y, v (inc x) y = i (Cb t.val x y)) ∧ ∀ x y, v x (inc y) = i (A t.val x y) := by
    obtain ⟨V,cV,eV⟩ := fills t
    exact fill t.val i V cV eV
  choose v cv ev₁ ev₂ using lift
  let M (g : H) : C(W,W) := ⟨u g,cu g⟩
  let i' : C(X,W) := ⟨i,ci⟩
  let b' (z : Z) := i'.comp (b z)
  let V (t : e.cell k) (x : Disk k) := (M (w t)).comp (v (rangeFactorization α t) x)
  have cV (t) : Continuous (V t) := (ContinuousMap.continuous_postcomp (M (w t))).comp (cv _)
  have hV (t) (x : Rim k) : V t (inc x) = b' (d' t x) := by
    ext y
    change u (w t) (v (rangeFactorization α t) (inc x) y) = i (b (e.map k t x) y)
    rw [ev₁,← ei,← hw t _ (sphere_subset_closedBall x.property),hb.equiv _ _ (rim_low (e:=e) _ x)]
    rfl
  have eV (t) (x : Disk k) (y : Rim j) : V t x (inc y) = i (a (d t x) y) := by
    change u (w t) (v (rangeFactorization α t) x (inc y)) = i (a (e.map k t x) y)
    rw [ev₂,← ei,← hw t _ x.property,ha.2 _ _ (disk_low (e:=e) (Nat.lt_succ_self k) _ x)]
    rfl
  obtain ⟨P,hP,hv⟩ := paste_skeleton (cw:=e) b' V hV
  refine ⟨P,⟨continuousOn_skeletonLT (cw:=e) ?_,?_,?_⟩,
    fun z hz x => congrArg (fun q : C(Disk j,W) => q x) (hP hz)⟩
  · intro l hl t
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with h|h
    · subst l
      simp_rw [hv t]
      exact cV _
    · have eq (x : Disk l) := hP (disk_low (e:=e) h t x)
      simp_rw [eq]
      exact (ContinuousMap.continuous_postcomp i').comp
        (hb.cont.comp_continuous (e.continuousOn l t).domRestrict (disk_low (e:=e) h t))
  · intro g z hz y
    obtain ⟨l,hl,t,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hz
    obtain ⟨t',ht⟩ := B.cellular g l t
    let q : Disk l := ⟨x,ball_subset_closedBall hx⟩
    change P (B.run g (e.map l t q)) y = u g (P (e.map l t q) y)
    rcases (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hl)).eq_or_lt with h|h
    · subst l
      obtain ⟨eα,ew⟩ := trans g t t' ht
      have erep : rangeFactorization α t' = rangeFactorization α t := Subtype.ext eα
      rw [ht _ q.property,hv t' q,hv t q]
      change u (w t') (v (rangeFactorization α t') q y) =
        u g (u (w t) (v (rangeFactorization α t) q y))
      rw [ew,erep,mu]
    · have low := disk_low (e:=e) h t q
      rw [hP (B.maps_skeletonLT g _ low),hP low]
      exact (congrArg i (hb.equiv g _ low y)).trans (ei _ _)
  · intro z hz y
    obtain ⟨l,hl,t,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hz
    let q : Disk l := ⟨x,ball_subset_closedBall hx⟩
    change P (e.map l t q) (inc y) = i (a (e.map l t q) y)
    rcases (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hl)).eq_or_lt with h|h
    · subst l
      rw [hv t q]
      exact eV t q y
    · have low := disk_low (e:=e) h t q
      rw [hP low]
      exact congrArg i (hb.edge _ low y)

private theorem initial (hf : ∀ g x, B.run g x = x → g = 1)
    (hx : Nonempty X) (fill : Fills n (univ : Set X) univ)
    (hm : ∀ g h x, r (g*h) x = r g (r h x)) (hc : ∀ g, Continuous (r g))
    (le : k+j ≤ n+1) (ha : Valid e B k r a) :
    ∃ b : Z → C(Disk j,X), Filled B k r a b := by
  induction k with
  | zero =>
    have empty (z : Z) (hz : z ∈ sk e 0) : False := by
      obtain ⟨l,hl,_⟩ := CWComplex.mem_skeletonLT_iff.mp hz
      exact Nat.not_lt_zero _ (ENat.natCast_lt_natCast.mp hl)
    exact ⟨fun _ => ContinuousMap.const _ (Classical.choice hx),
      ⟨continuousOn_const,fun _ z hz => (empty z hz).elim,fun z hz => (empty z hz).elim⟩⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih (by omega) (ha.monoSk (Nat.le_succ k))
    obtain ⟨I,_,F,cF,up⟩ := layer hf ha hb
    obtain ⟨p,hp,_⟩ := up X r hm hc id continuous_id (fun _ _ => rfl)
      (fun i => fills_disk hx fill (show k+j ≤ n by omega) (F i) (cF i))
    exact ⟨p,hp⟩

theorem disk_fill (hf : ∀ g x, B.run g x = x → g = 1)
    (hx : Nonempty X) (fill : Fills n (univ : Set X) univ)
    (hm : ∀ g h x, r (g*h) x = r g (r h x)) (hc : ∀ g, Continuous (r g))
    (le : k+j ≤ n+1) (ha : Valid e B (k+1) r a) :
    ∃ b : Z → Disk j → X, Valid e B k r b ∧ ∀ z ∈ sk e k, ∀ x, b z (inc x) = a z x := by
  obtain ⟨b,hb⟩ := initial hf hx fill hm hc le (ha.monoSk (Nat.le_succ k))
  exact ⟨fun z x => b z x,hb.valid,hb.edge⟩

theorem local_extension : LocalExtension := by
  intro H Z X _ _ _ _ e B k j n he hf hor hx hfill r _ hm hc a ha
  obtain ⟨b,hb⟩ := initial hf hx hfill hm hc he.le (ha.monoSk (Nat.le_succ k))
  have temp := layer hf ha hb
  rw [he] at temp
  obtain ⟨I,hI,f,cf,up⟩ := temp
  refine ⟨fun z x => b z x,hb.valid,hb.edge,I,hI hor,f,cf,?_⟩
  intro W _ u _ mu cu i ci ei fills
  obtain ⟨p,hp,ep⟩ := up W u mu cu i ci ei fills
  exact ⟨fun z x => p z x,hp.valid,ep,hp.edge⟩

end
end Schesler.Compress
