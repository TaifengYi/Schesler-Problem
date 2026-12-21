/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import LiftComplex
public import SphereLower

@[expose] public section


open Topology Metric Function

namespace Schesler.FlagSpace

noncomputable section
variable {V : Type} [LinearOrder V] {R : V → V → Prop}

theorem compact_support {K : Set (Realization R)} (h : IsCompact K) :
    ∃ C : Finset V, ∀ x ∈ K, supp x ⊆ C := by
  let cw := complex R
  let u (c : Σ n, FlagCell R n) : Finset V := face c.2
  have hK := Lowering.compact_cells (cw:=cw) h
  let T := hK.toFinset
  refine ⟨T.biUnion u,?_⟩
  intro x hx
  obtain ⟨n,s,z,hz,e⟩ := every_open_cell x
  have hm : (⟨n,s⟩ : Σ k, FlagCell R k) ∈ T :=
    hK.mem_toFinset.mpr ⟨x,hx,z,mem_ball_zero_iff.mpr hz,e⟩
  intro v hv
  apply Finset.mem_biUnion.mpr
  refine ⟨_,hm,?_⟩
  change v ∈ face s
  rwa [← supp_disk s hz,e]

end
end Schesler.FlagSpace
