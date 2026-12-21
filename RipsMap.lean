/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsSpace
public import BrownDelete
public import CellMaps

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler
noncomputable section

theorem FiniteCellAction.compact_skeleton_reps {G X : Type} [Group G] [TopologicalSpace X]
    [T2Space X] {cw : CWComplex (univ : Set X)} {r : G → X → X}
    (hr : FiniteCellAction G cw r) (m : ℕ) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ skeletonLT (univ : Set X) (m : ℕ∞) ∧
      ∀ y ∈ skeletonLT (univ : Set X) (m : ℕ∞), ∃ g : G, ∃ x ∈ K, r g x = y := by
  classical
  choose I inst a c rep using fun n : Fin m => orbitReps (hr.2.2.2.2.2.2 n.val)
  let (n : Fin m) : Finite (I n) := inst n
  let C (n : Fin m) (i : I n) := closedCell (C := (univ : Set X)) n.val (a n i)
  refine ⟨⋃ n, ⋃ i, C n i, isCompact_iUnion fun n =>
    isCompact_iUnion fun i => isCompact_closedCell,?_,?_⟩
  · intro x hx
    obtain ⟨n,i,hi⟩ := mem_iUnion₂.mp hx
    exact skeletonLT_mono (show (n.val : ℕ∞) + 1 ≤ m by exact_mod_cast n.isLt)
      (closedCell_subset_skeletonLT (C := (univ : Set X)) _ (a n i) hi)
  intro y hy
  obtain ⟨l,hl,i,x,hx,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
  let n : Fin m := ⟨l,ENat.natCast_lt_natCast.mp hl⟩
  obtain ⟨g,hg⟩ := rep n i
  exact ⟨g,_,mem_iUnion₂.mpr ⟨n,c n i,x,ball_subset_closedBall hx,rfl⟩,
    hg _ (ball_subset_closedBall hx)⟩

namespace Rips
open FlagSpace
attribute [local instance] FlagSpace.complex

variable {G Y : Type} [Group G] [TopologicalSpace Y] {k m : ℕ} [LinearOrder (Colored G k)]
    {S : Set G}
    {r : G → Realization (ColorRel (k:=k) S) → Realization (ColorRel (k:=k) S)}

/-- Map the coloured Rips complex through dimension m to a connected
model. The displacement bound follows from equivariance and compact
representatives, uniformly over all simplices and their vertices. -/
theorem realize
    (hr : FiniteCellAction G (complex (ColorRel (k:=k) S)) r)
    (er : ∀ g p, supp (r g p) = (supp p).image (translate g))
    (s : G → Y → Y) (h1 : ∀ x, s 1 x = x)
    (hm : ∀ g u x, s (g*u) x = s g (s u x)) (cs : ∀ g, Continuous (s g))
    (ny : Nonempty Y) (fy : Fills m (univ : Set Y) univ)
    (l : Y → G) (el : ∀ g x, l (s g x) = g * l x)
    (fl : ∀ K, IsCompact K → (l '' K).Finite) :
    ∃ (f : Realization (ColorRel (k:=k) S) → Y) (T : Set G),
      T.Finite ∧ ContinuousOn f {x | (supp x).card ≤ m+1} ∧
      ∀ x, (supp x).card ≤ m+1 → ∀ v ∈ supp x, v.val⁻¹ * l (f x) ∈ T := by
  obtain ⟨f,cf,ef,_⟩ := cell_section (m := m+1) hr h1 hm cs ny (fun _ _ => True)
    (fun _ _ _ _ => trivial) (fun n hn _ f cf _ => by
      obtain ⟨u,cu,eu⟩ := fills_disk ny fy (Nat.lt_succ_iff.mp hn) f cf
      exact ⟨u,cu,eu,fun _ => trivial⟩)
  have low (x : Realization (ColorRel (k:=k) S)) (hx : (supp x).card ≤ m+1) :
      x ∈ skeletonLT (univ : Set (Realization (ColorRel (k:=k) S))) ((m+1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_succ]
    exact (support_skeleton x).mpr hx
  obtain ⟨K,ck,sk,rep⟩ := hr.compact_skeleton_reps (m+1)
  obtain ⟨V,hV⟩ := compact_support ck
  have hL := fl (f '' K) (ck.image_of_continuousOn (cf.mono sk))
  let D (p : Colored G k × G) := p.1.val⁻¹ * p.2
  refine ⟨_,_,(V.finite_toSet.prod hL).image D,cf.mono (fun x => low x),?_⟩
  intro x hx v hv
  obtain ⟨g,y,hy,rfl⟩ := rep _ (low x hx)
  rw [er] at hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨(u,l (f y)),⟨hV y hy hu,⟨_,⟨y,hy,rfl⟩,rfl⟩⟩,?_⟩
  rw [ef _ _ (sk hy),el]
  change u.val⁻¹ * l (f y) = (g * u.val)⁻¹ * (g * l (f y))
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

end Rips
end
end Schesler
