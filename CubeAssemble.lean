/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeFlags
public import CubeFill
public import CentralIndex
public import SigmaAction
public import GraphNecessary

@[expose] public section


open Function Topology Topology.CWComplex Set
namespace Schesler
noncomputable section

/-- A central element detected in a group mapping onto a finite-index
subgroup gives a detected central element in the ambient group. -/
theorem central_image {J G : Type} [Group J] [Group G] {χ : G → ℝ}
    (hχ : ∀ g h, χ (g*h) = χ g + χ h) (ι : J →* G) (hi : ι.range.index ≠ 0)
    (hz : ∃ z : J, χ (ι z) ≠ 0 ∧ ∀ g, Commute z g) :
    ∃ z : G, χ z ≠ 0 ∧ ∀ g, Commute z g := by
  obtain ⟨z,hz,cz⟩ := hz
  refine central_finite_index ⟨hχ,ι z,hz⟩ ι.range hi ⟨ι.rangeRestrict z,hz,?_⟩
  intro g
  obtain ⟨u,rfl⟩ := ι.rangeRestrict_surjective g
  exact (cz u).map _

open Wall FlagSpace
attribute [local instance high] cubeOrder

variable {H V : Type} [Group H]
/-- Apply the finite-orbit action criterion to the subdivided cube
complex of the Artin kernel. Every flag stabilizer contains a pointwise
clique stabilizer with finite index. -/
theorem graph_sufficient (L : GraphAction H V)
    (hf : ∀ n, ∀ a : Fin n → V, AllF (pointFix L ⊤ a))
    (m : ℕ) (ho : OrbitTest L ⊤ m) : TypeF (ProductGroup L) m := by
  apply action_of_compression Compress.compression _ (cubeAction L m) m
    (cube_nonempty L m) (cube_fills L m) (fun j _ => cube_orbits L ho j)
  intro j _ s
  obtain ⟨p,_,a,ι,hinj,hi,_⟩ := cube_fix_index L (n:=j) (m:=m) s
  exact (typeF_finite_index ι hinj hi).mp (hf p a.val _)

/-- The character pulled back along the Artin semidirect product lies
in geometric Sigma whenever it detects each pointwise clique centre
through dimension m. Only type Fₘ of the product is needed here. -/
theorem sigma_graph (L : GraphAction H V) {χ : H → ℝ} {m : ℕ}
    (hf : TypeF (ProductGroup L) m) (hc : RealCharacter H χ)
    (ho : OrbitTest L ⊤ m)
    (hz : ∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t) :
    InSigma (ProductGroup L) (fun g => χ g.right) m := by
  obtain ⟨u,hu⟩ := hc.2
  apply sigma_action _ (cubeAction L m) hf ⟨fun g t => hc.1 g.right t.right,⟨1,u⟩,hu⟩
    (cube_nonempty L m) (cube_fills L m) (fun j _ => cube_orbits L ho j)
  intro j _ s
  obtain ⟨p,hp,a,ι,_,hi,he⟩ := cube_fix_index L (n:=j) (m:=m) s
  obtain ⟨z,hz',cz⟩ := hz p hp a
  apply central_image (fun g t => hc.1 g.val.right t.val.right) ι hi
  exact ⟨z,by rwa [he],cz⟩


/-- The geometric sufficiency half of graph-wreath finiteness. -/
theorem graph_wreath_sufficiency : GraphWreathSufficiency :=
  fun _ _ _ L hf m => graph_sufficient L hf m

/-- Discharge the original geometric Sigma action input in every degree. -/
theorem central_action : CentralActionInput :=
  fun _ _ _ L _ m hf hc ho _ => sigma_graph L (hf m) hc ho

end
end Schesler
