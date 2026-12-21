/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

import all SolutionCore
public import CheckedInputs
public import FlagCentre
public import FiniteCube

@[expose] public section

open Function Topology Metric Set
namespace Schesler
noncomputable section

/-- Pull back the free space of the quotient. All cells have precisely the
kernel for stabiliser and their orbits are unchanged. -/
theorem typeF_of_extension {J Q : Type} [Group J] [Group Q] (p : J →* Q)
    (hp : Surjective p) {m : ℕ} (hk : TypeF p.ker m) (hq : TypeF Q m) : TypeF J m := by
  obtain ⟨E,t,t2,c,cw,r,h1,hm,hc,hfree,_,hcells,hfew⟩ := (typeF_iff_action Q m).mp hq
  let A : ChartAction J cw :=
    { run := fun j => r (p j)
      unit := fun y => by simp only [map_one,h1]
      mul := fun i j y => by simp only [map_mul,hm]
      cont := fun j => hc (p j)
      cellular := fun j => hcells (p j) }
  apply cw_action_criterion J E cw A m
  · intro n hn
    obtain ⟨k,b,hb⟩ := hfew n hn
    refine ⟨k,b,fun u v huv => ?_⟩
    obtain ⟨q,hq'⟩ := hb u v huv
    obtain ⟨g,rfl⟩ := hp q
    exact ⟨g,hq'⟩
  · intro n _ s
    have he : A.fixCell s = p.ker := by
      apply SetLike.ext
      intro g
      change (∀ x ∈ closedBall 0 1, r (p g) (cw.map n s x) = cw.map n s x) ↔ p g = 1
      exact ⟨fun h => hfree _ _ (h 0 (mem_closedBall_self zero_le_one)),
        fun h x _ => by rw [h,h1]⟩
    rw [he]
    exact hk.mono (Nat.sub_le m n)

/-- Geometric finiteness in every degree is closed under extensions. -/
theorem allF_of_extension {J Q : Type} [Group J] [Group Q] (p : J →* Q)
    (hp : Surjective p) (hk : AllF p.ker) (hq : AllF Q) : AllF J :=
  fun m => typeF_of_extension p hp (hk m) (hq m)

open FlagSpace

/-- The group with one element acts freely on the one-point flag complex. -/
theorem allF_trivial (G : Type) [Group G] [Subsingleton G] : AllF G := by
  let R : Unit → Unit → Prop := fun _ _ => True
  let o : Realization R := vertex () trivial
  have unique (x : Realization R) : x = o := by
    obtain ⟨J,_,b,w,rfl⟩ := chart_onto x
    apply FlagSpace.ext
    intro f
    rw [show o = vertex (R := R) () trivial from rfl,vertex_apply]
    change ∑ i, w.val i * f (b i) = _
    have hb (i) : b i = () := Subsingleton.elim _ _
    simp only [hb,←Finset.sum_mul,w.property.2.1,one_mul]
  intro m
  apply typeF_of_partial_model G (Realization R) (complex R) (fun _ => id) m ⟨o⟩
  · exact ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ => continuous_id,
      fun _ _ _ => Subsingleton.elim _ _, fun _ _ i => ⟨i,fun _ _ => rfl⟩,
      fun _ _ => ⟨1,fun _ => 0,fun _ _ _ => ⟨1,fun _ _ => (unique _).trans (unique _).symm⟩⟩⟩
  · exact fun _ _ _ _ _ => ⟨o,fun _ => o,continuous_const,
      fun _ => (unique _).symm,fun _ => rfl,fun _ => trivial⟩

/-- The infinite cyclic group is the Artin group on one vertex. The
geometric finiteness argument for the graph action on that vertex only
uses finiteness for the trivial group. -/
theorem allF_integer : AllF (Multiplicative ℤ) := by
  let L := singletonGraph Unit
  have ht : artinAction L = 1 := by
    apply MonoidHom.ext
    intro x
    rw [Subsingleton.elim x 1, map_one, map_one]
  intro m
  have h : TypeF (ProductGroup L) m :=
    Short.graph_wreath_sufficiency (fun L k => Short.cube_fills L k) _ _ L (fun _ _ => allF_trivial _) m (fun _ _ =>
      ⟨1,fun _ => 0,fun _ _ _ => ⟨1,trivial,fun _ => Subsingleton.elim _ _⟩⟩)
  unfold ProductGroup at h
  rw [ht] at h
  exact typeF_equiv (SemidirectProduct.mulEquivProd.trans
    (MulEquiv.prodUnique.trans (oneGenerator Unit))) h

end
end Schesler
