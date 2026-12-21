/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import PrismProduct

@[expose] public section


open Set Metric

namespace Schesler.Prism
noncomputable section

/-- Glue maps on the two boundary faces of a product of disks. After any
postcomposition, an extension of the resulting sphere gives a simultaneous
extension of both faces, curried in the second variable. -/
theorem disk_pair {k j : ℕ} {X : Type} [TopologicalSpace X]
    (a : Disk k → Rim j → X) (b : Rim k → Disk j → X)
    (ca : Continuous (fun z : Disk k × Rim j => a z.1 z.2))
    (cb : Continuous (fun z : Rim k × Disk j => b z.1 z.2))
    (hab : ∀ x y, a (inc x) y = b x (inc y)) :
    ∃ f : Rim (k+j) → X, Continuous f ∧
      ∀ {W : Type} [TopologicalSpace W] (i : X → W) (u : Disk (k+j) → W),
      Continuous u → (∀ z, u (inc z) = i (f z)) →
      ∃ v : Disk k → C(Disk j,W), Continuous v ∧
        (∀ x y, v (inc x) y = i (b x y)) ∧ (∀ x y, v x (inc y) = i (a x y)) := by
  classical
  let p (x : Rim (k+j)) := (combine k j).symm (inc x)
  have cp : Continuous p := (combine k j).symm.continuous.comp continuous_inc
  let A := {x | (p x).2.val ∈ sphere 0 1}
  let B := {x | (p x).1.val ∈ sphere 0 1}
  have ha : IsClosed A := isClosed_sphere.preimage (continuous_subtypeVal.comp cp.snd)
  have hb : IsClosed B := isClosed_sphere.preimage (continuous_subtypeVal.comp cp.fst)
  have cov (x : Rim (k+j)) : x ∈ A ∨ x ∈ B := by
    apply Or.symm
    apply (combine_boundary (p x).1 (p x).2).mp
    rw [Prod.mk.eta,show combine k j (p x) = inc x from (combine k j).apply_symm_apply _]
    exact x.property
  let f (x : Rim (k+j)) := if h : x ∈ A then a (p x).1 ⟨(p x).2.val,h⟩
    else b ⟨(p x).1.val,(cov x).resolve_left h⟩ (p x).2
  have fa (x) (hx : x ∈ A) : f x = a (p x).1 ⟨(p x).2.val,hx⟩ := dite_eq_left hx
  have fb (x) (hx : x ∈ B) : f x = b ⟨(p x).1.val,hx⟩ (p x).2 := by
    unfold f
    split
    next h => exact hab ⟨(p x).1.val,hx⟩ ⟨(p x).2.val,h⟩
    next => rfl
  have cA : ContinuousOn f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e (x : A) : Rim j := ⟨(p x.val).2.val,x.property⟩
    have ce : Continuous e :=
      (continuous_subtypeVal.comp (cp.snd.comp continuous_subtypeVal)).subtype_mk _
    exact (ca.comp ((cp.fst.comp continuous_subtypeVal).prodMk ce)).congr
      fun x => (fa x.val x.property).symm
  have cB : ContinuousOn f B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e (x : B) : Rim k := ⟨(p x.val).1.val,x.property⟩
    have ce : Continuous e :=
      (continuous_subtypeVal.comp (cp.fst.comp continuous_subtypeVal)).subtype_mk _
    exact (cb.comp (ce.prodMk (cp.snd.comp continuous_subtypeVal))).congr
      fun x => (fb x.val x.property).symm
  refine ⟨f,continuousOn_univ.mp ((cA.union_of_isClosed cB ha hb).mono fun x _ => cov x),?_⟩
  intro W _ i u cu hu
  let V : C(Disk k × Disk j,W) := ⟨u ∘ combine k j,cu.comp (combine k j).continuous⟩
  refine ⟨V.curry,V.curry.continuous,?_,?_⟩
  · intro x y
    let q := (inc x,y)
    let z : Rim (k+j) := ⟨(combine k j q).val,
      (combine_boundary (inc x) y).mpr (Or.inl x.property)⟩
    have e : p z = q := (combine k j).symm_apply_apply q
    have h : z ∈ B := by
      change (p z).1.val ∈ sphere 0 1
      rw [e];exact x.property
    refine (hu z).trans (congrArg i ((fb z h).trans ?_))
    apply congrArg₂ b
    · exact Subtype.ext (congrArg (fun q : Disk k × Disk j => q.1.val) e)
    · exact congrArg Prod.snd e
  · intro x y
    let q := (x,inc y)
    let z : Rim (k+j) := ⟨(combine k j q).val,
      (combine_boundary x (inc y)).mpr (Or.inr y.property)⟩
    have e : p z = q := (combine k j).symm_apply_apply q
    have h : z ∈ A := by
      change (p z).2.val ∈ sphere 0 1
      rw [e];exact y.property
    refine (hu z).trans (congrArg i ((fa z h).trans ?_))
    apply congrArg₂ a
    · exact congrArg Prod.fst e
    · exact Subtype.ext (congrArg (fun q : Disk k × Disk j => q.2.val) e)

end
end Schesler.Prism
