module

public import Solution

@[expose] public section

open Metric Topology Set Function

namespace Schesler
noncomputable section
variable (G : Type) [Group G]

/-- A free cellular G-space of dimension at most n, with finitely many
orbits of cells through dimension m. -/
structure Stage (m n : ℕ) where
  E : Type
  [top : TopologicalSpace E]
  [t2 : T2Space E]
  cw : CWComplex (univ : Set E)
  r : G → E → E
  one : ∀ x, r 1 x = x
  mul : ∀ g h x, r (g*h) x = r g (r h x)
  cont : ∀ g, Continuous (r g)
  free : ∀ g x, r g x = x → g = 1
  cells : ∀ g k (i : cw.cell k), ∃ j : cw.cell k, ∀ z ∈ closedBall 0 1,
    r g (cw.map k i z) = cw.map k j z
  few : ∀ k ≤ m, Few (fun i j : cw.cell k => ∃ g, ∀ z ∈ closedBall 0 1,
    r g (cw.map k i z) = cw.map k j z)
  dim : ∀ k > n, IsEmpty (cw.cell k)
  ne : Nonempty E

attribute [instance] Stage.top Stage.t2

namespace Stage
variable {G} {m n : ℕ}

/-- Old cells retain their characteristic maps in a one-stage enlargement. -/
structure Step (X : Stage G m n) (Y : Stage G m (n+1)) where
  incl : X.E → Y.E
  emb : IsClosedEmbedding incl
  equiv : ∀ g x, incl (X.r g x) = Y.r g (incl x)
  cells : ∀ k, k ≤ n → X.cw.cell k ≃ Y.cw.cell k
  chart : ∀ k (hk : k ≤ n) (i : X.cw.cell k) (z : Fin k → ℝ), z ∈ closedBall 0 1 →
    incl (X.cw.map k i z) = Y.cw.map k (cells k hk i) z
  extend : ∀ u : X.E → ℝ, Continuous u → ∃ v : Y.E → ℝ, Continuous v ∧ ∀ x, v (incl x) = u x

def Good (X : Stage G m n) : Prop := Fills n (univ : Set X.E) univ
end Stage
end
end Schesler
