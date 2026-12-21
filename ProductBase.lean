/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import LiftComplex
public import SigmaIndex

@[expose] public section


open Function Topology Topology.CWComplex Set Metric
namespace Schesler
noncomputable section

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
  (d : CWComplex (univ : Set E)) (c : CWComplex (univ : Set Y))

structure WeakProd (d : CWComplex (univ : Set E)) (c : CWComplex (univ : Set Y)) where
  fst : E
  snd : Y

structure PairCell (n : ℕ) where
  k : ℕ
  j : ℕ
  dim : k + j = n
  left : d.cell k
  right : c.cell j

namespace WeakProd

def chart {k j : ℕ} (a : d.cell k) (b : c.cell j) (p : Prism.Disk k × Prism.Disk j) :
    WeakProd d c := ⟨d.map k a p.1, c.map j b p.2⟩

instance : TopologicalSpace (WeakProd d c) :=
  ⨆ (k : ℕ) (j : ℕ) (a : d.cell k) (b : c.cell j),
    TopologicalSpace.coinduced (chart d c a b) inferInstance

theorem continuous_chart {k j : ℕ} (a : d.cell k) (b : c.cell j) :
    Continuous (chart d c a b) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup_of_le k (le_iSup_of_le j (le_iSup_of_le a (le_iSup_of_le b le_rfl)))

theorem continuous_out {Z : Type} [TopologicalSpace Z] {f : WeakProd d c → Z}
    (h : ∀ (k j : ℕ) (a : d.cell k) (b : c.cell j), Continuous (f ∘ chart d c a b)) :
    Continuous f :=
  continuous_iSup_dom.mpr fun k => continuous_iSup_dom.mpr fun j =>
    continuous_iSup_dom.mpr fun a => continuous_iSup_dom.mpr fun b =>
      continuous_coinduced_dom.mpr (h k j a b)

variable {d c} {G : Type} [Group G] (L : ChartAction G d) (A : ChartAction G c)

def act (g : G) (x : WeakProd d c) : WeakProd d c :=
  ⟨L.run g x.fst,A.run g x.snd⟩

theorem act_one (x : WeakProd d c) : act L A 1 x = x := by
  rw [act,L.unit,A.unit]

theorem act_mul (g h : G) (x : WeakProd d c) : act L A (g*h) x = act L A g (act L A h x) := by
  rw [act,L.mul,A.mul]
  rfl

theorem act_continuous (g : G) : Continuous (act L A g) := by
  apply continuous_out
  intro k j a b
  obtain ⟨a',ha⟩ := L.cellular g _ a
  obtain ⟨b',hb⟩ := A.cellular g _ b
  apply (continuous_chart d c a' b').congr
  intro p
  simp only [comp_apply,chart,act,ha _ p.1.property,hb _ p.2.property]

theorem act_free (hf : ∀ g x, L.run g x = x → g = 1) (g : G) (x : WeakProd d c)
    (h : act L A g x = x) : g = 1 := hf g x.fst (congrArg WeakProd.fst h)

def level [T2Space E] [T2Space Y] (d : CWComplex (univ : Set E)) (c : CWComplex (univ : Set Y)) (n : ℕ) :
    Set (WeakProd d c) := {x | ∃ a b : ℕ, a+b ≤ n ∧
      x.fst ∈ skeleton (univ : Set E) (a : ℕ∞) ∧ x.snd ∈ skeleton (univ : Set Y) (b : ℕ∞)}

def ChartContinuous {X : Type} [TopologicalSpace X] (n : ℕ) (f : WeakProd d c → X) : Prop :=
  ∀ (k j : ℕ), k+j ≤ n → ∀ (a : d.cell k) (b : c.cell j),
    Continuous (f ∘ chart d c a b)

end WeakProd

open WeakProd

def Compression : Prop :=
  ∀ {G E Y X : Type} [Group G] [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
    [T2Space E] [T2Space Y] [ContractibleSpace E]
    {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)}
    (L : ChartAction G d) (A : ChartAction G c) (n : ℕ),
    (∀ g x, L.run g x = x → g = 1) →
    (∀ j ≤ n+1, A.finiteOrbits j) →
    (∀ j ≤ n+1, ∀ s : c.cell j, TypeF (A.fixCell s) (n+1-j)) →
    Nonempty X → Fills n (univ : Set X) univ →
    ∀ (r : G → X → X), (∀ x, r 1 x = x) → (∀ g h x, r (g*h) x = r g (r h x)) →
    (∀ g, Continuous (r g)) →
    ∃ b : WeakProd d c → X, ChartContinuous n b ∧
      (∀ g x, x ∈ level d c n → b (act L A g x) = r g (b x)) ∧
    ∃ (I : Type) (_ : Finite I) (f : I → Prism.Rim (n+1) → X), (∀ i, Continuous (f i)) ∧
    ∀ (W : Type) [TopologicalSpace W] (u : G → W → W),
      (∀ x, u 1 x = x) → (∀ g h x, u (g*h) x = u g (u h x)) → (∀ g, Continuous (u g)) →
      ∀ i : X → W, Continuous i → (∀ g x, i (r g x) = u g (i x)) →
      (∀ a, ∃ v : Prism.Disk (n+1) → W, Continuous v ∧
        ∀ x : Prism.Rim (n+1), v (Prism.inc x) = i (f a x)) →
      ∃ p : WeakProd d c → W, ChartContinuous (n+1) p ∧ EqOn p (i ∘ b) (level d c n)

end
namespace Compress
open Prism

variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] [T2Space Z]
    (e : CWComplex (univ : Set Z))

def sk (k : ℕ) : Set Z := skeletonLT (univ : Set Z) (k : ℕ∞)

def Valid {H : Type} [Group H] (B : ChartAction H e) (k : ℕ) (r : H → X → X)
    {P : Type} [TopologicalSpace P] (f : Z → P → X) : Prop :=
    ContinuousOn (fun a : Z × P => f a.1 a.2) (sk e k ×ˢ univ) ∧
    ∀ h z, z ∈ sk e k → ∀ p, f (B.run h z) p = r h (f z p)

def LocalExtension : Prop :=
  ∀ {H Z X : Type} [Group H] [TopologicalSpace Z] [T2Space Z] [TopologicalSpace X]
    {e : CWComplex (univ : Set Z)} (B : ChartAction H e) (k j n : ℕ),
    k+j = n+1 →
    (∀ g x, B.run g x = x → g = 1) → B.finiteOrbits k →
    Nonempty X → Fills n (univ : Set X) univ →
    ∀ (r : H → X → X), (∀ x, r 1 x = x) → (∀ g h x, r (g*h) x = r g (r h x)) →
    (∀ g, Continuous (r g)) →
    ∀ a : Z → Rim j → X, Valid e B (k+1) r a →
    ∃ b : Z → Disk j → X, Valid e B k r b ∧
      (∀ z ∈ sk e k, ∀ x, b z (inc x) = a z x) ∧
    ∃ (I : Type) (_ : Finite I) (f : I → Rim (n+1) → X), (∀ i, Continuous (f i)) ∧
    ∀ (W : Type) [TopologicalSpace W] (u : H → W → W),
      (∀ x, u 1 x = x) → (∀ g h x, u (g*h) x = u g (u h x)) → (∀ g, Continuous (u g)) →
      ∀ i : X → W, Continuous i → (∀ g x, i (r g x) = u g (i x)) →
      (∀ z, ∃ v : Disk (n+1) → W, Continuous v ∧
        ∀ x : Rim (n+1), v (inc x) = i (f z x)) →
      ∃ p : Z → Disk j → W, Valid e B (k+1) u p ∧
        (∀ z ∈ sk e k, ∀ x, p z x = i (b z x)) ∧
        (∀ z ∈ sk e (k+1), ∀ x, p z (inc x) = i (a z x))

end Compress
end Schesler
