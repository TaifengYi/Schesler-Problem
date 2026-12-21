/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaPush
public import CoverAction
public import CoverCW
public import SkeletonAction
public import SkeletonFills

@[expose] public section


open Function Topology Topology.CWComplex Set

namespace Schesler
noncomputable section

variable {K : Type} [Group K] {m : ℕ} {χ : K → ℝ}

/-- Build the model on the intrinsic skeleton of the contractible cover,
with the deck action transferred along the given fundamental-group isomorphism. -/
theorem TypeF.finiteSigmaModel (hf : TypeF K m) : FiniteSigmaModel K m := by
  obtain ⟨Y, tY, t2, conn, cw, fin, ⟨y, ⟨e⟩⟩, E, tE, ct, p, hp, hc⟩ := hf
  obtain ⟨t2E,r,r1,rm,rc,rf,rk,rp,rt⟩ := cover_action y e p hp hc
  obtain ⟨d,cell,orb⟩ := cover_cw cw p hp hc r r1 rm rc rf rk rp rt
  obtain ⟨d',s,ns,ds,hs⟩ := skeleton_action d r m
    ⟨r1,rm,rc,rf,rk,cell,fun i hi => orb i (fin i hi)⟩ inferInstance
  exact ⟨_,inferInstance,inferInstance,d',s,ns,ds,skeleton_fills d m,hs⟩

/-- Ascent only needs type F in the specified degree. -/
theorem sigma_finite_index (hK : TypeF K m) {J : Type} [Group J]
    (ι : J →* K) (hinj : Injective ι) (hi : ι.range.index ≠ 0)
    (hc : RealCharacter K χ) :
    InSigma J (fun j => χ (ι j)) m ↔ InSigma K χ m := by
  refine ⟨fun hj => ?_,fun hk => hk.restrict ι hinj hi⟩
  obtain ⟨Y,tY,t2,cw,r,ny,hd,fy,hr⟩ := hK.finiteSigmaModel
  exact InSigma.ascend_on ι hinj hi hc hj hr hd ny fy
    (fun _ ch eh => sphere_lower hd hr ch eh)

/-- Discharges the finite-index geometric Sigma hypothesis in the circle construction. -/
theorem sigma_index : Circle.SigmaIndexInput :=
  fun _ _ _ _ ι hinj hi hK _ hc m => (sigma_finite_index (hK m) ι hinj hi hc).mp

/-- Geometric Sigma contains every character ray detecting the centre. -/
theorem sigma_of_central (hK : TypeF K m) (hc : RealCharacter K χ)
    (hz : ∃ z, χ z ≠ 0 ∧ ∀ g, Commute z g) : InSigma K χ m := by
  obtain ⟨Y,tY,t2,cw,r,ny,hd,fy,hr⟩ := hK.finiteSigmaModel
  obtain ⟨h,ch,eh⟩ := equivariant_height hr hd hc
  exact ⟨hc,Or.inr ⟨Y,tY,t2,cw,r,h,ny,hd,fy,hr,ch,eh,
    controlled_of_raises hr hd ny fy ch eh (sphere_lower hd hr ch eh)
      (raises_of_central hr hc eh hz)⟩⟩

/-- The central action criterion holds in every degree for graph actions whose
central cyclic subgroups have finite vertex orbits. In particular, it applies
to every action on a finite graph. -/
theorem sigma_graph_periodic {V : Type} (L : GraphAction K V)
    (hK : TypeF (ProductGroup L) m) (hc : RealCharacter K χ) (ho : OrbitTest L ⊤ m)
    (witness : ∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t)
    (period : ∀ z : K, (∀ g, Commute z g) →
      ∀ v, (Set.range fun k : ℕ => L.act (z^k) v).Finite) :
    InSigma (ProductGroup L) (fun g => χ g.right) m := by
  obtain ⟨x,hx⟩ := hc.2
  have he : RealCharacter (ProductGroup L) (fun g => χ g.right) :=
    ⟨fun g h => hc.1 g.right h.right,⟨1,x⟩,hx⟩
  by_cases hm : m = 0
  · exact ⟨he,Or.inl hm⟩
  exact sigma_of_central hK he
    (periodic_graph_center L hc (Nat.pos_of_ne_zero hm) ho witness period)

theorem sigma_graph_finite {V : Type} [Finite V] (L : GraphAction K V)
    (hK : TypeF (ProductGroup L) m) (hc : RealCharacter K χ) (ho : OrbitTest L ⊤ m)
    (witness : ∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t) :
    InSigma (ProductGroup L) (fun g => χ g.right) m :=
  sigma_graph_periodic L hK hc ho witness (fun _ _ _ => Set.toFinite _)

end
end Schesler
