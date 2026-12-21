/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import ProductBase

@[expose] public section

open Function Topology Topology.CWComplex Metric Set

namespace Schesler.Compress
open Prism

private theorem param_cont {E X P : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] [TopologicalSpace P] [LocallyCompactSpace P]
    (d : CWComplex (univ : Set E)) (k : ℕ) (f : E → P → X)
    (h : ∀ u < k, ∀ a : d.cell u, Continuous (fun p : Disk u × P => f (d.map u a p.1) p.2)) :
    ContinuousOn (fun p : E × P => f p.1 p.2) (sk d k ×ˢ univ) := by
  classical
  rcases isEmpty_or_nonempty P with hp|hP
  · exact continuous_of_discreteTopology.continuousOn
  let p := Classical.choice hP
  have aux (x : E) : ∃ g : C(P,X), x ∈ sk d k → ∀ t, g t = f x t := by
    by_cases e : x ∈ sk d k
    · obtain ⟨u,hu,a,z,hz,rfl⟩ := mem_skeletonLT_iff.mp e
      let s : Disk u := ⟨z,ball_subset_closedBall hz⟩
      exact ⟨⟨_,(h u (ENat.natCast_lt_natCast.mp hu) a).comp
        ((continuous_const (y:=s)).prodMk continuous_id)⟩,fun _ _ => rfl⟩
    exact ⟨ContinuousMap.const _ (f x p),fun e' => (e e').elim⟩
  choose F eF using aux
  have cF : ContinuousOn F (sk d k) := by
    apply continuousOn_skeletonLT (cw:=d)
    intro u hu a
    let m : C(Disk u × P,X) := ⟨_,h u hu a⟩
    apply m.curry.continuous.congr
    intro z
    exact ContinuousMap.ext fun t => (eF _ (CWComplex.skeletonLT_mono
      (show (u : ℕ∞) + 1 ≤ k by exact_mod_cast hu)
      (CWComplex.closedCell_subset_skeletonLT (C := (univ : Set E)) u a
        ⟨z.val,z.property,rfl⟩)) t).symm
  exact ((cF.comp continuous_fst.continuousOn (show MapsTo Prod.fst
    (sk d k ×ˢ (univ : Set P)) (sk d k) from fun _ h => h.1)).eval
    continuous_snd.continuousOn).congr (fun z hz => (eF _ hz.1 z.2).symm)

/-- Joint continuity along the boundary of a cell after restricting the
other variable to a skeleton. Both variables may have infinitely many cells. -/
theorem boundary_cont {E Y X : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace X]
    {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)} {j k : ℕ}
    (b : WeakProd d c → X) (s : c.cell j)
    (h : ∀ u v : ℕ, u < k → v < j → ∀ a : d.cell u, ∀ t : c.cell v,
      Continuous (b ∘ WeakProd.chart d c a t)) :
    ContinuousOn (fun p : E × Prism.Rim j => b ⟨p.1,c.map j s p.2⟩) (sk d k ×ˢ univ) := by
  apply param_cont d k (fun x (y : Rim j) => b ⟨x,c.map j s y⟩)
  intro u hu a
  have H := param_cont c j (fun y (x : Disk u) => b ⟨d.map u a x,y⟩)
    (fun v hv t => (h u v hu hv a t).comp continuous_swap)
  have cd : Continuous (fun p : Rim j => c.map j s p) :=
    (c.continuousOn j s).domRestrict.comp continuous_inc
  exact H.comp_continuous ((cd.comp continuous_snd).prodMk continuous_fst)
    (fun z => ⟨cellFrontier_subset_skeletonLT (C := (univ : Set Y)) j s
      ⟨z.2.val,z.2.property,rfl⟩,mem_univ _⟩)

end Schesler.Compress
