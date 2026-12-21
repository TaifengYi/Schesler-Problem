/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import AttachTop

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler
noncomputable section

/-- For a cellular action with finitely many top-dimensional cell orbits,
extension across the top cells is reduced to fillings for one finite
family of attaching maps. Only the lower-skeleton map is equivariant. -/
theorem finite_extend {J Y Z : Type} [Group J] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] {cw : CWComplex (univ : Set Z)}
    {r : J → Z → Z} {s : J → Y → Y} {n : ℕ} (hr : FiniteCellAction J cw r)
    (hd : ∀ k > n+1, IsEmpty (cw.cell k)) (b : Z → Y)
    (cb : ContinuousOn b (skeletonLT (univ : Set Z) ((n+1 : ℕ) : ℕ∞)))
    (eb : ∀ g z, z ∈ skeletonLT (univ : Set Z) ((n+1 : ℕ) : ℕ∞) → b (r g z) = s g (b z)) :
    ∃ (A : Type) (_ : Finite A) (f : A → Prism.Rim (n+1) → Y),
      (∀ a, Continuous (f a)) ∧
      ∀ (W : Type) [TopologicalSpace W] (u : J → W → W), (∀ g, Continuous (u g)) →
        ∀ i : Y → W, Continuous i → (∀ g x, i (s g x) = u g (i x)) →
          (∀ a, ∃ v : Prism.Disk (n+1) → W, Continuous v ∧
            ∀ x : Prism.Rim (n+1), v (Prism.inc x) = i (f a x)) →
          ∃ c : Z → W, Continuous c ∧
            EqOn c (i ∘ b) (skeletonLT (univ : Set Z) ((n+1 : ℕ) : ℕ∞)) := by
  obtain ⟨A,fin,rep,code,h⟩ := orbitReps (hr.2.2.2.2.2.2 (n+1))
  choose g hg using h
  have fr (j : cw.cell (n+1)) (x : Prism.Rim (n+1)) :
      cw.map (n+1) j x ∈ skeletonLT (univ : Set Z) ((n+1 : ℕ) : ℕ∞) :=
    CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set Z)) (n+1) j
      ⟨x.val,x.property,rfl⟩
  let f (a : A) (x : Prism.Rim (n+1)) := b (cw.map (n+1) (rep a) x)
  have cf (a : A) : Continuous (f a) :=
    cb.comp_continuous ((cw.continuousOn _ (rep a)).comp_continuous continuous_subtypeVal
      (fun x : Prism.Rim (n+1) => sphere_subset_closedBall x.property)) (fr _)
  refine ⟨A,fin,f,cf,?_⟩
  intro W _ u cu i ci ei fill
  choose v cv ev using fill
  let d (j : cw.cell (n+1)) := u (g j) ∘ v (code j)
  have cd (j) : Continuous (d j) := (cu _).comp (cv _)
  have ed (j) (x : Prism.Rim (n+1)) :
      d j (Prism.inc x) = (i ∘ b) (cw.map (n+1) j x) := by
    unfold d
    rw [comp_apply,ev,comp_apply,
        ←hg j x (sphere_subset_closedBall x.property),eb _ _ (fr _ _),ei]
  obtain ⟨c,cc,ec,_⟩ := extend_top hd (ci.comp_continuousOn cb) cd ed
  exact ⟨c,cc,ec⟩

end
end Schesler
