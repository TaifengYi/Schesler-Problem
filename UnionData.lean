module

public import Stage

@[expose] public section

open Metric Topology Set Function
namespace Schesler.Stage

variable {G : Type} [Group G] {m : ℕ}

structure UnionData (X : ∀ n : ℕ, Stage G m n) where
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
  inc : ∀ n, (X n).E → E
  emb : ∀ n, IsClosedEmbedding (inc n)
  sk : ∀ n, range (inc n) = (CWComplex.skeleton (univ : Set E) (n : ℕ∞) : Set E)

attribute [instance] UnionData.top UnionData.t2
end Schesler.Stage
