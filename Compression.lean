/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import LayerGlue
public import CoherentReps
public import LocalExtension

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler.Compress
noncomputable section
open Prism

variable {G E Y X W : Type} [Group G] [TopologicalSpace E] [T2Space E] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace X] [TopologicalSpace W]
    {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)}
    {L : ChartAction G d} {A : ChartAction G c} {r : G → X → X} {u : G → W → W}
    {k j n : ℕ}

omit [TopologicalSpace X] [TopologicalSpace W] in
/-- Paired partial maps agree on the overlap after gluing a new layer:
check the old region, and the new open product cells separately. -/
theorem glue_agree (R : Reps A j) (he : k+j = n)
    {b b' : WeakProd d c → X} {p p' : WeakProd d c → W} (i : X → W)
    (ei : ∀ g x, i (r g x) = u g (i x))
    (v : R.I → E → Disk j → X) (w : R.I → E → Disk j → W)
    (h0 : EqOn b' b (region d c n j))
    (h1 : EqOn p' p (region d c (n+1) j))
    (h2 : EqOn p (i ∘ b) (region d c n j))
    (hb : ∀ s x, x ∈ sk d k → ∀ z : Disk j, b' ⟨x,c.map j s z⟩ = R.send L r v s x z)
    (hp : ∀ s x, x ∈ sk d (k+1) → ∀ z : Disk j, p' ⟨x,c.map j s z⟩ = R.send L u w s x z)
    (hv : ∀ a x, x ∈ sk d k → ∀ z, w a x z = i (v a x z)) :
    EqOn p' (i ∘ b') (region d c n (j+1)) := by
  have old (z : WeakProd d c) (hz : z ∈ region d c n j) : p' z = i (b' z) := by
    have hz' : z ∈ region d c (n+1) j := by
      obtain ⟨a,ha,hx,hy⟩ := hz
      exact ⟨a,ha,sk_le (by omega) hx,hy⟩
    rw [h1 hz',h0 hz,h2 hz,comp_apply]
  rintro ⟨x,y⟩ ⟨a,ha,(hx : x ∈ sk d (n-a)),(hy : y ∈ sk c (a+1))⟩
  rcases (Nat.le_of_lt_succ ha).eq_or_lt with h|h
  · subst a
    obtain ⟨m,hm,s,z,hz,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
    have hm' := Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hm)
    rcases hm'.eq_or_lt with rfl|hmj
    · let t : Disk m := ⟨z,ball_subset_closedBall hz⟩
      have hxx : x ∈ sk d k := sk_le (by omega) hx
      change p' ⟨x,c.map m s t⟩ = i (b' ⟨x,c.map m s t⟩)
      rw [hp s x (sk_le (Nat.le_succ _) hxx),hb s x hxx,Reps.send,Reps.send,ei,
        hv _ _ (sk_preserve L _ _ hxx)]
    · exact old _ (low_region hmj (sk_le (by omega) hx)
        (chart_mem s ⟨z,ball_subset_closedBall hz⟩ (Nat.lt_succ_self _)))
  · exact old _ (low_region h hx hy)

/-- Induction invariant. The two levels differ by one in total dimension.
A finite family records all sphere maps whose images must be filled. -/
def CanExtend (L : ChartAction G d) (A : ChartAction G c) (r : G → X → X) (n j : ℕ) : Prop :=
  ∃ b : WeakProd d c → X, Layer L A r (n+1) j b ∧
    ∃ (I : Type) (_ : Finite I) (f : I → Rim (n+1) → X), (∀ i, Continuous (f i)) ∧
    ∀ (W : Type) [TopologicalSpace W] (u : G → W → W),
      (∀ x, u 1 x = x) → (∀ g h x, u (g*h) x = u g (u h x)) → (∀ g, Continuous (u g)) →
      ∀ i : X → W, Continuous i → (∀ g x, i (r g x) = u g (i x)) →
      (∀ a, ∃ v : Disk (n+1) → W, Continuous v ∧
        ∀ x : Rim (n+1), v (inc x) = i (f a x)) →
      ∃ p : WeakProd d c → W, Layer L A u (n+2) j p ∧ EqOn p (i ∘ b) (region d c (n+1) j)

theorem start (nx : Nonempty X) : CanExtend L A r n 0 := by
  let b : WeakProd d c → X := fun _ => Classical.choice nx
  have empty (k : ℕ) : region d c k 0 = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨v,hv,_⟩
    exact Nat.not_lt_zero _ hv
  refine ⟨b,⟨fun _ _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩,
    Empty,inferInstance,fun t => t.elim,fun t => t.elim,?_⟩
  · rw [empty]
    exact fun _ _ h => h.elim
  intro W _ u _ _ _ i _ _ _
  refine ⟨i ∘ b,⟨fun _ _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩,fun _ _ => rfl⟩
  rw [empty]
  exact fun _ _ h => h.elim

theorem step [ContractibleSpace E] (loc : LocalExtension)
    (L : ChartAction G d) (A : ChartAction G c) (hd : k+j = n+1)
    (free : ∀ g x, L.run g x = x → g = 1)
    (orbits : A.finiteOrbits j)
    (fix : ∀ s : c.cell j, TypeF (A.fixCell s) k)
    (nx : Nonempty X) (fx : Fills n (univ : Set X) univ)
    (r : G → X → X) (r1 : ∀ x, r 1 x = x)
    (rm : ∀ g h x, r (g*h) x = r g (r h x)) (rc : ∀ g, Continuous (r g))
    (ih : CanExtend L A r n j) : CanExtend L A r n (j+1) := by
  obtain ⟨b,hb,I,fin,f,cf,ex⟩ := ih
  obtain ⟨J,finJ,s,code,g,move,same⟩ := coherent_reps A j orbits
  let R : Reps A j := ⟨J,s,code,g,move,same⟩
  have fr (a : R.I) : ∀ g x, (restrict L (A.fixCell (R.rep a))).run g x = x → g = 1 :=
    fun _ _ e => Subtype.ext (free _ _ e)
  choose v cv ev M finM F cF next using fun a : R.I =>
    local_compression loc _ hd (fr a) (fix _) nx fx (fun g => r g.val)
      r1 (fun g h => rm g.val h.val) (fun g => rc g.val)
      _ (boundary_valid hb hd (R.rep a))
  obtain ⟨b',hb',eqb,evb⟩ := glue hb hd (R.send L r v)
    (R.send_cont L r rc v cv) (R.send_equiv L r rm v cv) (R.send_inc L r v hb hd ev)
  let _ (a : R.I) : Finite (M a) := finM a
  let fn : I ⊕ (Σ a, M a) → Rim (n+1) → X := Sum.elim f (fun z => F z.1 z.2)
  have cfn (a) : Continuous (fn a) := by
    cases a with
    | inl i => exact cf i
    | inr z => exact cF z.1 z.2
  refine ⟨b',hb',_,inferInstance,fn,cfn,?_⟩
  intro W _ u u1 um uc i ci ei fill
  obtain ⟨p,hp,eqp⟩ := ex W u u1 um uc i ci ei (fun a => fill (.inl a))
  have hd' : k+1+j = n+2 := by omega
  have agree (a : R.I) (x) (hx : x ∈ sk d (k+1)) (z) :
      boundary p (R.rep a) x z = i (boundary b (R.rep a) x z) :=
    eqp (by rw [← hd]; exact on_rim hx (R.rep a) z)
  choose w cw ew ew' using fun a : R.I =>
    next a W (fun g => u g.val) u1 (fun g h => um g.val h.val) (fun g => uc g.val)
      i ci (fun g => ei g.val) (fun t => fill (.inr ⟨a,t⟩))
      _ (boundary_valid hp hd' (R.rep a)) (agree a)
  obtain ⟨p',hp',eqp',ewp⟩ := glue hp hd' (R.send L u w)
    (R.send_cont L u uc w cw) (R.send_equiv L u um w cw) (R.send_inc L u w hp hd' ew')
  exact ⟨p',hp',glue_agree R hd i ei v w eqb eqp' eqp evb ewp ew⟩

theorem full_region (d : CWComplex (univ : Set E)) (c : CWComplex (univ : Set Y)) :
    WeakProd.level d c n ⊆ region d c (n+1) (n+2) := by
  rintro z ⟨a,b,h,ha,hb⟩
  refine ⟨b,by omega,sk_le (show a+1 ≤ n+1-b by omega) ?_,?_⟩
  · rwa [sk_succ]
  · rwa [sk_succ]

theorem compress_of_local (loc : LocalExtension) : Compression := by
  intro G E Y X _ _ _ _ _ _ _ d c L A n free orbits fix nx fx r r1 rm rc
  have ex (j : ℕ) (hj : j ≤ n+2) : CanExtend L A r n j := by
    induction j with
    | zero => exact start nx
    | succ j ih =>
      have h : j ≤ n+1 := by omega
      exact step loc L A (Nat.sub_add_cancel h) free (orbits _ h) (fix _ h)
        nx fx r r1 rm rc (ih (by omega))
  obtain ⟨b,hb,I,fin,f,cf,fill⟩ := ex (n+2) le_rfl
  refine ⟨b,fun a v h => hb.1 a v (by omega) (by omega),
    fun g x hx => hb.2 g x (full_region d c hx),I,fin,f,cf,?_⟩
  intro W _ u u1 um uc i ci ei hs
  obtain ⟨p,hp,ep⟩ := fill W u u1 um uc i ci ei hs
  exact ⟨p,fun a v h => hp.1 a v (by omega) (by omega),ep.mono (full_region d c)⟩

/-- The finite obstruction family for cellular actions with finite orbits
and stabilizers satisfying the degree-shifted geometric finiteness bound. -/
theorem compression : Compression := compress_of_local local_extension

end
end Schesler.Compress
