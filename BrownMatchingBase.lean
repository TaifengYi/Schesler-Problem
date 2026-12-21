/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import LiftComplex

@[expose] public section


open Function Set
namespace Schesler

namespace DyadicAction.Forest.Stein

def Good (n : ℕ) (x : Finset ℕ) :=
  x.Nonempty ∧ (∀ i ∈ x, i < n) ∧ ∀ i ∈ x, i+1 ∉ x

def Matching (n : ℕ) (x y : Finset ℕ) :=
  Good n x ∧ Good n y ∧ (x ⊆ y ∨ y ⊆ x)

end DyadicAction.Forest.Stein

namespace FlagSpace
noncomputable section
variable {V W : Type} {R : V → V → Prop} {T : W → W → Prop}

def relabelWeights (f : V → W) (hf : ∀ x y, R x y → T (f x) (f y))
    {I : Type} [Fintype I] (a : I → V) (w : Weights R a) : Weights T (f ∘ a) :=
  ⟨w.val,w.property.1,w.property.2.1,fun i j hi hj => hf _ _ (w.property.2.2 i j hi hj)⟩

def relabel (f : V → W) (hf : ∀ x y, R x y → T (f x) (f y))
    (x : Realization R) : Realization T where
  eval p := x.eval (p ∘ f)
  finite := by
    obtain ⟨I,_,a,w,rfl⟩ := chart_onto x
    exact ⟨I,_,_,relabelWeights f hf a w,rfl⟩

theorem relabel_continuous (f : V → W) (hf : ∀ x y, R x y → T (f x) (f y)) :
    Continuous (relabel f hf) := by
  apply continuous_out
  intro I _ a
  exact continuous_chart.comp (continuous_param (g := relabelWeights f hf a)
    fun _ => continuous_val _)

/-- A retraction on the permitted simplices induces a retraction on realizations. -/
theorem fills_retract {m : ℕ} (f : V → W) (g : W → V)
    (hf : ∀ x y, R x y → T (f x) (f y)) (hg : ∀ x y, T x y → R (g x) (g y))
    (he : ∀ x, R x x → g (f x) = x) (h : Fills m (univ : Set (Realization T)) univ) :
    Fills m (univ : Set (Realization R)) univ := by
  have e (x : Realization R) : relabel g hg (relabel f hf x) = x := by
    obtain ⟨I,_,a,w,rfl⟩ := chart_onto x
    apply ext
    intro p
    change (∑ i, w.val i * p (g (f (a i)))) = ∑ i, w.val i * p (a i)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hw : w.val i = 0
    · simp [hw]
    rw [he _ (w.property.2.2 i i hw hw)]
  intro k hk u cu _
  obtain ⟨b,v,cv,v0,v1,_⟩ := h k hk _ ((relabel_continuous f hf).comp cu)
    (fun _ => mem_univ _)
  exact ⟨relabel g hg b,_,(relabel_continuous g hg).comp cv,
    fun x => (congrArg _ (v0 x)).trans (e (u x)),fun x => congrArg _ (v1 x),fun _ => mem_univ _⟩

theorem supp_relabel [LinearOrder V] [LinearOrder W] (f : V → W)
    (hf : ∀ x y, R x y → T (f x) (f y)) (x : Realization R) :
    supp (relabel f hf x) ⊆ (supp x).image f := by
  intro y hy
  by_contra h
  apply (mem_supp _ _).mp hy
  change x.eval (fun v => if f v = y then 1 else 0) = 0
  rw [← eval_supp]
  exact Finset.sum_eq_zero fun v hv => by
    rw [ite_eq_right (show f v ≠ y from fun e => h (Finset.mem_image.mpr ⟨v,hv,e⟩)),mul_zero]

end
end FlagSpace
end Schesler
