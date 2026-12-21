/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import ActionCollar
public import BoundaryCont

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler.Compress
noncomputable section
open Prism

variable {G E Y X W : Type} [Group G] [TopologicalSpace E] [T2Space E] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace X] [TopologicalSpace W]
    {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)}
    {L : ChartAction G d} {A : ChartAction G c} {r : G → X → X}
    {k j n : ℕ}

def restrict (L : ChartAction G d) (H : Subgroup G) : ChartAction H d where
  run g := L.run g.val
  unit := L.unit
  mul g h := L.mul g.val h.val
  cont g := L.cont g.val
  cellular g := L.cellular g.val

def region (d : CWComplex (univ : Set E)) (c : CWComplex (univ : Set Y))
    (n j : ℕ) : Set (WeakProd d c) :=
  {z | ∃ v < j, z.fst ∈ sk d (n-v) ∧ z.snd ∈ sk c (v+1)}

def Layer (L : ChartAction G d) (A : ChartAction G c) (r : G → X → X)
    (n j : ℕ) (b : WeakProd d c → X) : Prop :=
  (∀ u v : ℕ, u+v < n → v < j → ∀ a : d.cell u, ∀ t : c.cell v,
    Continuous (b ∘ WeakProd.chart d c a t)) ∧
  ∀ g x, x ∈ region d c n j → b (WeakProd.act L A g x) = r g (b x)

theorem chart_mem {u a : ℕ} (i : d.cell u) (x : Disk u) (h : u < a) :
    d.map u i x ∈ sk d a :=
  sk_le h (show d.map u i x ∈ sk d (u+1) from by
    rw [sk,Nat.cast_succ]
    exact closedCell_subset_skeletonLT (C := (univ : Set E)) u i ⟨x.val,x.property,rfl⟩)

theorem low_region {v : ℕ} {x : E} {y : Y}
    (h : v < j) (hx : x ∈ sk d (n-v)) (hy : y ∈ sk c (v+1)) :
    (⟨x,y⟩ : WeakProd d c) ∈ region d c n j := ⟨v,h,hx,hy⟩

theorem on_rim {x : E} (hx : x ∈ sk d (k+1)) (s : c.cell j) (w : Rim j) :
    (⟨x,c.map j s w⟩ : WeakProd d c) ∈ region d c (k+j) j := by
  have hy : c.map j s w ∈ sk c j :=
    cellFrontier_subset_skeletonLT (C := (univ : Set Y)) j s ⟨w.val,w.property,rfl⟩
  cases j with
  | zero => rw [sk_empty] at hy; cases hy
  | succ j => exact low_region (v:=j) (by omega) (sk_le (by omega) hx) hy

def boundary (b : WeakProd d c → X) (s : c.cell j) (x : E) (w : Rim j) := b ⟨x,c.map j s w⟩

theorem boundary_valid {b : WeakProd d c → X} (h : Layer L A r n j b) (he : k+j = n)
    (s : c.cell j) :
    Valid d (restrict L (A.fixCell s)) (k+1) (fun g => r g.val) (boundary b s) := by
  subst n
  refine ⟨boundary_cont b s (fun u v hu hv => h.1 u v (by omega) hv),?_⟩
  intro g x hx w
  have hg := h.2 g.val _ (on_rim hx s w)
  simp only [WeakProd.act,g.property _ (sphere_subset_closedBall w.property)] at hg
  exact hg

/-- The finite list of cells used to parameterize a whole layer.
The selected index is constant along orbits. -/
structure Reps (A : ChartAction G c) (j : ℕ) where
  I : Type
  [fin : Finite I]
  rep : I → c.cell j
  code : c.cell j → I
  g : c.cell j → G
  move : ∀ a, ∀ x ∈ closedBall 0 1,
    A.run (g a) (c.map j (rep (code a)) x) = c.map j a x
  same : ∀ u (a b : c.cell j), (∀ x ∈ closedBall 0 1,
    A.run u (c.map j a x) = c.map j b x) → code a = code b
attribute [instance] Reps.fin

namespace Reps
variable (R : Reps A j) (L : ChartAction G d) (r : G → X → X)
    (rm : ∀ g h x, r (g*h) x = r g (r h x)) (rc : ∀ g, Continuous (r g))
    (v : R.I → E → Disk j → X)

def send (s : c.cell j) (x : E) (w : Disk j) :=
  r (R.g s) (v (R.code s) (L.run (R.g s)⁻¹ x) w)

def Good (k : ℕ) :=
  ∀ i, Valid d (restrict L (A.fixCell (R.rep i))) k (fun g => r g.val) (v i)

omit [T2Space Y] in
include rc in
theorem send_cont (hv : R.Good L r v k) (s : c.cell j) :
    ContinuousOn (fun z : E × Disk j => R.send L r v s z.1 z.2) (sk d k ×ˢ univ) := by
  exact (rc (R.g s)).comp_continuousOn ((hv (R.code s)).1.comp
    (((L.cont _).comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ hz => ⟨sk_preserve L _ _ hz.1,mem_univ _⟩))

omit [T2Space Y] in
include rm in
theorem send_equiv (hv : R.Good L r v k) (g : G) (s t : c.cell j)
    (hm : ∀ x ∈ closedBall 0 1, A.run g (c.map j s x) = c.map j t x)
    (x : E) (hx : x ∈ sk d k) (w : Disk j) :
    R.send L r v t (L.run g x) w = r g (R.send L r v s x w) := by
  have he := R.same g s t hm
  let a := (R.g t)⁻¹ * g * R.g s
  have ha : a ∈ A.fixCell (R.rep (R.code s)) := by
    intro z hz
    rw [show a = _ * R.g s from rfl,A.mul,R.move s z hz,A.mul,hm z hz]
    conv_lhs => rw [← R.move t z hz,←A.mul,inv_mul_cancel,A.unit]
    rw [he]
  have hi := (hv (R.code s)).2 ⟨a,ha⟩ _ (sk_preserve L (R.g s)⁻¹ k hx) w
  change v (R.code s) (L.run a (L.run (R.g s)⁻¹ x)) w =
    r a (v (R.code s) (L.run (R.g s)⁻¹ x) w) at hi
  rw [← L.mul,show a * (R.g s)⁻¹ = (R.g t)⁻¹ * g from mul_inv_cancel_right _ _, L.mul] at hi
  rw [send,send,←he,hi,←rm,←rm]
  unfold a
  rw [←mul_assoc,mul_inv_cancel_left]

theorem send_inc {b : WeakProd d c → X} (hb : Layer L A r n j b) (he : k+j = n)
    (ev : ∀ i x, x ∈ sk d k → ∀ w, v i x (inc w) = boundary b (R.rep i) x w)
    (s : c.cell j) (x : E) (hx : x ∈ sk d k) (w : Rim j) :
    R.send L r v s x (inc w) = boundary b s x w := by
  subst n
  have h1 := sk_preserve L (R.g s)⁻¹ k hx
  rw [send,ev _ _ h1,boundary,←hb.2 (R.g s) _
    (on_rim (sk_le (Nat.le_succ k) h1) _ _)]
  simp only [WeakProd.act,←L.mul,mul_inv_cancel,L.unit,R.move s _ (sphere_subset_closedBall w.property)]
  rfl

end Reps
end
end Schesler.Compress
