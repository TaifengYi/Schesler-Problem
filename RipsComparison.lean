/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsFP
public import RipsGeometric
public import RipsBridge
public import SigmaIndex

@[expose] public section


open Set Topology
namespace Schesler
open Resolution Rips


variable {G : Type} [Group G] {m : ℕ} (R : Type) [CommRing R] [Nontrivial R]

/-- A single geometric argument handles the group ring and the positive
monoid ring. No nonvanishing hypothesis on the height character is needed. -/
theorem Rips.typeFP_of_model {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {M : Submonoid G} {χ : G → ℝ} {cw : CWComplex (univ : Set Y)} {r : G → Y → Y}
    {h : Y → ℝ} (hc : ∀ x y, χ (x*y) = χ x + χ y) (mem : ∀ g, g ∈ M ↔ 0 ≤ χ g)
    (ne : Nonempty Y) (dim : ∀ i > m, IsEmpty (cw.cell i))
    (hf : Fills m (univ : Set Y) univ) (hr : FiniteCellAction G cw r)
    (ch : Continuous h) (eh : ∀ g y, h (r g y) = χ g + h y)
    (fill : ∀ t : ℝ, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y}) : TypeFP M R m :=
  typeFP_of_criterion hc mem
    (criterion_of_diagram (geometric M mem hc hr dim ne hf ch eh fill))

/-- A finite CW model through degree m yields a finite free resolution
through degree m over every nonzero commutative coefficient ring. -/
theorem TypeF.typeFP (hG : TypeF G m) : TypeFP G R m := by
  obtain ⟨Y,tY,t2,cw,r,ne,dim,hf,hr⟩ := hG.finiteSigmaModel
  apply (Circle.typeFP_equiv (Submonoid.topEquiv (M:=G))).mp
  refine Rips.typeFP_of_model R (χ := fun _ => 0) (h := fun _ => 0)
    (fun _ _ => (zero_add _).symm) (fun _ => iff_of_true trivial le_rfl)
    ne dim hf hr continuous_const (fun _ _ => (zero_add _).symm) ?_
  intro t
  refine ⟨min t 0,min_le_left _ _,?_⟩
  intro k hk f cf _
  obtain ⟨a,H,cH,h0,h1,_⟩ := hf k hk f cf (fun _ => mem_univ _)
  exact ⟨a,H,cH,h0,h1,fun _ => min_le_right t (0:ℝ)⟩

/-- Homotopical Sigma implies homological Sigma, using only the model
in the definition of membership for this degree. -/
theorem InSigma.homSigma {χ : G → ℝ} (hs : InSigma G χ m) : HomSigma G R χ m := by
  obtain ⟨hc,h⟩ := hs
  refine ⟨hc,?_⟩
  rcases h with rfl|⟨Y,tY,t2,cw,r,h,ne,dim,hf,hr,ch,eh,fill⟩
  · exact fp_zero _ _
  exact Rips.typeFP_of_model R (χ:=χ) hc.1 (fun _ => Iff.rfl)
    ne dim hf hr ch eh fill

theorem comparison_input : Circle.ComparisonInput := by
  intro G _ m R _ _
  exact ⟨fun h => h.typeFP R,fun _ _ h => h.homSigma R⟩

end Schesler
