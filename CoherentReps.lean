/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import ProductBase

@[expose] public section


open Function Topology Metric Set

namespace Schesler.Compress

/-- Refine a finite colour certificate to an actual choice of one index
per orbit, even in the presence of nontrivial stabilizers. -/
theorem coherent_reps {G Y : Type} [Group G] [TopologicalSpace Y]
    {c : CWComplex (univ : Set Y)} (A : ChartAction G c) (j : ℕ) (h : A.finiteOrbits j) :
    ∃ (I : Type) (_ : Finite I) (s : I → c.cell j) (code : c.cell j → I) (g : c.cell j → G),
      (∀ a, ∀ x ∈ closedBall 0 1, A.run (g a) (c.map j (s (code a)) x) = c.map j a x) ∧
      ∀ (u : G) (a b : c.cell j), (∀ x ∈ closedBall 0 1,
        A.run u (c.map j a x) = c.map j b x) → code a = code b := by
  classical
  obtain ⟨I,fi,s,q,hs⟩ := orbitReps h
  let P (a : c.cell j) (i : I) := ∃ g, ∀ x ∈ closedBall 0 1,
    A.run g (c.map j (s i) x) = c.map j a x
  have ex (a : c.cell j) : ∃ i, P a i := ⟨q a,hs a⟩
  let code (a : c.cell j) := Classical.choose (ex a)
  have ec (a : c.cell j) : P a (code a) := Classical.choose_spec (ex a)
  choose g hg using ec
  refine ⟨I,fi,s,code,g,hg,fun u a b e => ?_⟩
  have same : P a = P b := by
    funext i
    apply propext
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨u*z,fun x hx => by rw [A.mul,hz x hx,e x hx]⟩
    · rintro ⟨z,hz⟩
      exact ⟨u⁻¹*z,fun x hx => by rw [A.mul,hz x hx,← e x hx,← A.mul,inv_mul_cancel,A.unit]⟩
  unfold code
  congr 1

end Schesler.Compress
