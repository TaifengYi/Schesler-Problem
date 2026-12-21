/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import ActionAssemble
public import Compression

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler
noncomputable section
namespace Compress
open Prism

variable {G E Y X : Type} [Group G] [TopologicalSpace E] [T2Space E] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace X]
    {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)}
    {L : ChartAction G d} {A : ChartAction G c} {r : G → X → X}
    {χ : G → ℝ} {h : X → ℝ} {k j n : ℕ}

/-- Translate the free model by a central element of positive height.
The tracks of the cellular homotopy from the identity land at most one
skeleton higher. -/
theorem central_shift [ContractibleSpace E] (free : ∀ g x, L.run g x = x → g = 1)
    (hc : ∀ g h, χ (g*h) = χ g + χ h)
    (hz : ∃ z, χ z ≠ 0 ∧ ∀ g, Commute z g) :
    ∃ (z : G) (R : RetractData L L), 0 < χ z ∧ R.p = L.run z ∧ R.q = id := by
  obtain ⟨u,hu,hcom⟩ := hz
  have hp : ∃ z, 0 < χ z ∧ ∀ g, Commute z g := by
    rcases ne_iff_lt_or_gt.mp hu with hn|hp
    · have h1 : χ 1 = 0 := by
        have e := hc 1 1
        rw [one_mul] at e
        linarith
      have e := hc u u⁻¹
      rw [mul_inv_cancel,h1] at e
      exact ⟨u⁻¹,by linarith, fun g => (hcom g).inv_left⟩
    exact ⟨u,hp,hcom⟩
  obtain ⟨z,hz,cz⟩ := hp
  have ep (g : G) (x) : L.run z (L.run g x) = L.run g (L.run z x) := by
    rw [← L.mul,← L.mul,(cz g).eq]
  obtain ⟨H,cH,eH,hH,sH⟩ := L.shift free (L.run z) (L.cont z) ep (L.maps_skeleton z)
  refine ⟨z,⟨L.run z,id,H,L.cont z,continuous_id,cH,ep,fun _ _ => rfl,eH,
    sk_preserve L z,fun _ _ h => h,?_,fun x => (hH x).1,fun x => (hH x).2⟩,
    hz,rfl,rfl⟩
  intro k x hx t
  cases k with
  | zero => rw [sk_empty] at hx; cases hx
  | succ k =>
    rw [sk_succ] at hx ⊢
    exact sH k x hx t

/-- For a fixed compact part of the free model it suffices to control
the prescribed boundary over the tracks of *one* central translation.
Subsequent translations raise the entire inner disk, retaining the same
boundary on every iteration. -/
theorem raise_disk (free : ∀ g x, L.run g x = x → g = 1)
    (nx : Nonempty X) (fx : Fills n (univ : Set X) univ)
    (rm : ∀ g u x, r (g*u) x = r g (r u x)) (rc : ∀ g, Continuous (r g))
    (ch : Continuous h) (eh : ∀ g x, h (r g x) = χ g + h x)
    (hd : k+j = n+1) {a : E → Rim j → X} (ha : Valid d L (k+1) r a)
    (z : G) (R : RetractData L L) (hz : 0 < χ z) (hp : R.p = L.run z) (hq : R.q = id)
    {D : Set E} (cd : IsCompact D) (sd : D ⊆ sk d k)
    (t : ℝ) (high : ∀ x ∈ D, ∀ w τ, t ≤ h (a (R.H x τ) w)) :
    ∃ b : E → Disk j → X, Valid d L k r b ∧
      (∀ x ∈ sk d k, ∀ w, b x (inc w) = a x w) ∧ ∀ x ∈ D, ∀ w, t ≤ h (b x w) := by
  obtain ⟨b,hb,eb⟩ := disk_fill free nx fx rm rc hd.le ha
  have cg : ContinuousOn (fun p : E × Disk j => h (b p.1 p.2)) (D ×ˢ univ) :=
    ch.comp_continuousOn (hb.1.mono (fun _ hx => ⟨sd hx.1,hx.2⟩))
  obtain ⟨l,hl⟩ := ((cd.prod isCompact_univ).image_of_continuousOn cg).bddBelow
  have up (N : ℕ) : ∃ v : E → Disk j → X, Valid d L k r v ∧
      (∀ x ∈ sk d k, ∀ w, v x (inc w) = a x w) ∧
      ∀ x ∈ D, ∀ w, min t (l + N * χ z) ≤ h (v x w) := by
    induction N with
    | zero =>
      refine ⟨b,hb,eb,fun x hx w => ?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact (min_le_right _ _).trans (hl ⟨(x,w),⟨hx,mem_univ _⟩,rfl⟩)
    | succ N ih =>
      obtain ⟨v,hv,ev,mv⟩ := ih
      refine ⟨R.back a v,R.back_valid ha hv (hq.symm ▸ ev),fun x _ => R.back_inc a v x,?_⟩
      intro x hx w
      rw [RetractData.back,hp,collar]
      split
      · exact (min_le_left _ _).trans (high x hx _ _)
      · rw [hv.2 _ _ (sd hx),eh,Nat.cast_succ,add_mul,one_mul]
        refine le_trans ?_ (add_le_add_right (mv x hx _) (χ z))
        rcases min_choice t (l + N * χ z) with e|e
        · rw [e]
          exact (min_le_left _ _).trans (le_add_of_nonneg_left hz.le)
        · rw [e]
          exact le_trans (min_le_right _ _) (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt ((t-l)/χ z)
  obtain ⟨v,hv,ev,mv⟩ := up N
  exact ⟨v,hv,ev,fun x hx w => le_trans
    (le_min le_rfl (by linarith [(div_lt_iff₀ hz).mp hN])) (mv x hx w)⟩

/-- Uniform height control can be prescribed on arbitrary compact
subsets of both factors of a partial product. -/
def CanRaise (L : ChartAction G d) (A : ChartAction G c) (r : G → X → X)
    (h : X → ℝ) (n j : ℕ) : Prop :=
  ∀ (D : Set E) (C : Set Y), IsCompact D → IsCompact C → ∀ t : ℝ,
    ∃ b : WeakProd d c → X, Layer L A r (n+1) j b ∧
    ∀ x ∈ D, ∀ y ∈ C, (⟨x,y⟩ : WeakProd d c) ∈ region d c (n+1) j →
      t ≤ h (b ⟨x,y⟩)

theorem raise_start (nx : Nonempty X) : CanRaise L A r h n 0 := by
  intro _ _ _ _ _
  refine ⟨fun _ => Classical.choice nx,⟨fun _ _ _ e => (Nat.not_lt_zero _ e).elim,?_⟩,?_⟩
  · rintro g x ⟨u,hu,_⟩
    exact (Nat.not_lt_zero _ hu).elim
  · rintro _ _ _ _ ⟨u,hu,_⟩
    exact (Nat.not_lt_zero _ hu).elim

/-- Add one row of product cells. Compactness reduces the new cells
meeting the test set to finitely many. To raise the new interiors we
first raise the previous rows on the finitely many translated tracks. -/
theorem raise_step [ContractibleSpace E]
    (L : ChartAction G d) (A : ChartAction G c) (hd : k+j = n+1)
    (free : ∀ g x, L.run g x = x → g = 1)
    (orbits : A.finiteOrbits j)
    (fix : ∀ s : c.cell j, ∃ z : A.fixCell s, χ z.val ≠ 0 ∧ ∀ g, Commute z g)
    (nx : Nonempty X) (fx : Fills n (univ : Set X) univ)
    (rm : ∀ g u x, r (g*u) x = r g (r u x)) (rc : ∀ g, Continuous (r g))
    (hc : RealCharacter G χ) (ch : Continuous h) (eh : ∀ g x, h (r g x) = χ g + h x)
    (ih : CanRaise L A r h n j) : CanRaise L A r h n (j+1) := by
  intro D C cd cc t
  obtain ⟨J,finJ,s,code,g,move,same⟩ := coherent_reps A j orbits
  let R : Reps A j := ⟨J,s,code,g,move,same⟩
  let T := {i : c.cell j | (C ∩ openCell (C := (univ : Set Y)) j i).Nonempty}
  have fin : T.Finite := Set.Finite.of_injOn (f := Sigma.mk (β := c.cell) j)
    (fun _ e => e) sigma_mk_injective.injOn (Lowering.compact_cells (cw := c) cc)
  let _ : Finite T := fin
  let D' := ⋃ i : T, L.run (R.g i.val)⁻¹ '' (D ∩ sk d k)
  have cd' : IsCompact D' := isCompact_iUnion fun i =>
    (cd.inter_right (skeletonLT (univ : Set E) (k : ℕ∞)).closed).image (L.cont _)
  have sd' : D' ⊆ sk d k := by
    intro x hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact sk_preserve L _ _ hy.2
  obtain ⟨t',ht'⟩ := (finite_range fun i : T => t - χ (R.g i.val)).bddAbove
  have fr (a : R.I) : ∀ g x, (restrict L (A.fixCell (R.rep a))).run g x = x → g = 1 :=
    fun _ _ e => Subtype.ext (free _ _ e)
  choose z P hz hp hq using fun a : R.I =>
    central_shift (χ := fun g : A.fixCell (R.rep a) => χ g.val) (fr a)
      (fun g u => hc.1 g.val u.val) (fix (R.rep a))
  let F (a : R.I) (p : E × unitInterval) := (P a).H p.1 p.2
  have cF (a : R.I) : Continuous (F a) := ((P a).cH.comp continuous_fst).eval continuous_snd
  let U := ⋃ a, F a '' (D' ×ˢ univ)
  let V := ⋃ a, closedCell (C := (univ : Set Y)) j (R.rep a)
  have cu : IsCompact U := isCompact_iUnion fun a => (cd'.prod isCompact_univ).image (cF a)
  have cv : IsCompact V := isCompact_iUnion fun _ => isCompact_closedCell
  obtain ⟨b,hb,high⟩ := ih (D ∪ U) (C ∪ V) (cd.union cu) (cc.union cv) (max t t')
  have hh (a : R.I) (x) (hx : x ∈ D') (w : Rim j) (τ : unitInterval) :
      t' ≤ h (boundary b (R.rep a) ((P a).H x τ) w) := by
    refine (le_max_right _ _).trans (high _ (Or.inr (mem_iUnion.mpr ⟨a,(x,τ),
      ⟨hx,mem_univ _⟩,rfl⟩)) _ (Or.inr (mem_iUnion.mpr ⟨a,w.val,
        sphere_subset_closedBall w.property,rfl⟩)) ?_)
    rw [← hd]
    exact on_rim ((P a).sH k _ (sd' hx) τ) _ _
  choose v cv' ev highv using fun a : R.I =>
    raise_disk (fr a) nx fx (fun g u => rm g.val u.val) (fun g => rc g.val)
      ch (fun g => eh g.val) hd (boundary_valid hb hd (R.rep a))
      (z a) (P a) (hz a) (hp a) (hq a) cd' sd' t' (hh a)
  obtain ⟨b',hb',eqb,evb⟩ := glue hb hd (R.send L r v)
    (R.send_cont L r rc v cv') (R.send_equiv L r rm v cv') (R.send_inc L r v hb hd ev)
  have old (x) (hx : x ∈ D) (y) (hy : y ∈ C)
      (hm : (⟨x,y⟩ : WeakProd d c) ∈ region d c (n+1) j) : t ≤ h (b' ⟨x,y⟩) := by
    rw [eqb hm]
    exact (le_max_left _ _).trans (high x (Or.inl hx) y (Or.inl hy) hm)
  refine ⟨b',hb',?_⟩
  rintro x hx y hy ⟨a,ha,(hx' : x ∈ sk d (n+1-a)),(hy' : y ∈ sk c (a+1))⟩
  rcases (Nat.le_of_lt_succ ha).eq_or_lt with e|e
  · subst a
    obtain ⟨m,hm,i,w,hw,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy'
    rcases (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hm)).eq_or_lt with e|e
    · subst m
      let q : Disk j := ⟨w,ball_subset_closedBall hw⟩
      have hxk : x ∈ sk d k := sk_le (by omega) hx'
      have hi : i ∈ T := ⟨_,hy,w,hw,rfl⟩
      have hi' : t - χ (R.g i) ≤ t' := ht' ⟨⟨i,hi⟩,rfl⟩
      have hm : L.run (R.g i)⁻¹ x ∈ D' := mem_iUnion.mpr ⟨⟨i,hi⟩,x,⟨hx,hxk⟩,rfl⟩
      change t ≤ h (b' ⟨x,c.map j i q⟩)
      rw [evb i x hxk,Reps.send,eh]
      exact (sub_le_iff_le_add'.mp (hi'.trans (highv _ _ hm _)))
    · exact old x hx _ hy (low_region e (sk_le (by omega) hx')
        (chart_mem i ⟨w,ball_subset_closedBall hw⟩ (Nat.lt_succ_self _)))
  · exact old x hx y hy (low_region e hx' hy')

end Compress
open WeakProd Compress

variable {G E X Y : Type} [Group G] [TopologicalSpace E] [T2Space E] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] {χ : G → ℝ} {m : ℕ}

/-- The free model admits an equivariant map into the total m-skeleton
of the weak product. Compose with a partial map raised on the image of
a compact set meeting every orbit. -/
theorem raises_of_action [ContractibleSpace E] {d : CWComplex (univ : Set E)}
    {c : CWComplex (univ : Set Y)} {e : CWComplex (univ : Set X)}
    (L : ChartAction G d) (A : ChartAction G c)
    (free : ∀ g x, L.run g x = x → g = 1)
    (ny : Nonempty Y) (fy : Fills m (univ : Set Y) univ)
    (ho : ∀ j ≤ m, A.finiteOrbits j)
    (hs : ∀ j ≤ m, ∀ s : c.cell j, ∃ z : A.fixCell s, χ z.val ≠ 0 ∧ ∀ g, Commute z g)
    {r : G → X → X} {h : X → ℝ}
    (hr : FiniteCellAction G e r) (hd : ∀ i > m, IsEmpty (e.cell i))
    (nx : Nonempty X) (fx : Fills m (univ : Set X) univ)
    (hc : RealCharacter G χ) (ch : Continuous h) (eh : ∀ g x, h (r g x) = χ g + h x) :
    RaisesHeight r h := by
  have hf : Fills m (univ : Set (WeakProd d c)) univ := fills_of fy
  have hnz : Nonempty (WeakProd d c) := ⟨⟨Classical.arbitrary E,Classical.choice ny⟩⟩
  let P (_ : X) (z : WeakProd d c) := z ∈ level d c m
  obtain ⟨a,ca,ea,ha⟩ := cell_section (m := m+1) hr (act_one L A)
    (act_mul L A) (act_continuous L A) hnz P
    (fun g _ _ h => act_level L A g h) (fun k hk _ f cf ef => by
      obtain ⟨u,cu,eu⟩ := fills_disk hnz hf (Nat.lt_succ_iff.mp hk) f cf
      obtain ⟨v,cv,hv,ev⟩ := Lowering.relative_disk (WeakProd.cw d c) (Nat.lt_succ_iff.mp hk) cu
      refine ⟨v,cv,fun x => ?_,fun x => ?_⟩
      · apply Eq.trans _ (eu x)
        apply ev
        rw [eu]
        exact (level_eq d c m ▸ (show f x ∈ level d c m from ef x) : f x ∈
          (skeleton (univ : Set (WeakProd d c)) (m : ℕ∞) : Set _))
      · unfold P
        rw [level_eq]
        exact hv x)
  have htop := skeletonLT_top_of_dim (cw := e) hd
  rw [htop] at ca
  have ac := continuousOn_univ.mp ca
  have full (x) : x ∈ (skeletonLT (univ : Set X) ((m+1 : ℕ) : ℕ∞) : Set X) :=
    htop.symm ▸ mem_univ _
  have hmem (x) : a x ∈ level d c m := ha x (full x)
  have can (j : ℕ) (hj : j ≤ m+1) : CanRaise L A r h m j := by
    induction j with
    | zero => exact raise_start nx
    | succ j ih =>
      have hj' : j ≤ m := Nat.le_of_succ_le_succ hj
      exact raise_step L A (Nat.sub_add_cancel hj'.step) free (ho j hj') (hs j hj')
        nx fx hr.2.1 hr.2.2.1 hc ch eh (ih hj'.step)
  obtain ⟨K,ck,reps⟩ := hr.compact_reps hd
  obtain ⟨t,ht⟩ := (ck.image ch).bddAbove
  obtain ⟨b,hb,high⟩ := can _ le_rfl _ _ (ck.image ((WeakProd.continuous_fst d c).comp ac))
    (ck.image ((WeakProd.continuous_snd d c).comp ac)) (t+1)
  have cb : ChartContinuous m b := fun u v huv => hb.1 u v (by omega) (by omega)
  have mem (x) : a x ∈ region d c (m+1) (m+1) := by
    obtain ⟨u,v,huv,hu,hv⟩ := hmem x
    refine ⟨v,by omega,sk_le (show u+1 ≤ m+1-v by omega) ?_,?_⟩
    · rwa [sk_succ]
    · rwa [sk_succ]
  have eq (g : G) (x) : (b ∘ a) (r g x) = r g ((b ∘ a) x) :=
    (congrArg b (ea g x (full x))).trans (hb.2 g _ (mem x))
  refine ⟨b ∘ a,1,(chart_cont cb).comp_continuous ac hmem,eq,one_pos,?_⟩
  intro y
  obtain ⟨g,x,hx,rfl⟩ := reps y
  have upper : h x ≤ t := ht ⟨x,hx,rfl⟩
  have lower : t+1 ≤ h ((b ∘ a) x) :=
    high _ ⟨x,hx,rfl⟩ _ ⟨x,hx,rfl⟩ (mem x)
  rw [eq,eh,eh]
  linarith

/-- Geometric Sigma action criterion for a character detecting a central
element of every cell stabilizer. No finiteness condition is imposed
on the stabilizers themselves. -/
theorem sigma_action (c : CWComplex (univ : Set Y)) (A : ChartAction G c)
    (hG : TypeF G m) (hc : RealCharacter G χ)
    (ny : Nonempty Y) (fy : Fills m (univ : Set Y) univ)
    (ho : ∀ j ≤ m, A.finiteOrbits j)
    (hs : ∀ j ≤ m, ∀ a : c.cell j, ∃ z : A.fixCell a, χ z.val ≠ 0 ∧ ∀ g, Commute z g) :
    InSigma G χ m := by
  obtain ⟨E,t,t2,hE,d,l,h1,hm,hl,free,_,ht,_⟩ := (typeF_iff_action G 0).mp (typeF_zero G)
  let L : ChartAction G d := ⟨l,h1,hm,hl,ht⟩
  obtain ⟨X,tX,t2X,e,r,nx,hd,fx,hr⟩ := hG.finiteSigmaModel
  obtain ⟨h,ch,eh⟩ := equivariant_height hr hd hc
  exact ⟨hc,Or.inr ⟨X,tX,t2X,e,r,h,nx,hd,fx,hr,ch,eh,
    controlled_of_raises hr hd nx fx ch eh (sphere_lower hd hr ch eh)
      (raises_of_action L A free ny fy ho hs hr hd nx fx hc ch eh)⟩⟩

end
end Schesler
