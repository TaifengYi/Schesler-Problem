module

public import StageBase
public import CWContractible
public import GeometryImports

@[expose] public section


open Topology Function Set Metric
namespace Schesler
noncomputable section

set_option maxHeartbeats 1000000 in
/-- A real-valued continuous function on a closed subset of a Hausdorff
CW complex extends. Apply Tietze only in the metrizable parameter disks,
on the union of the attaching sphere with the preimage of the closed set. -/
theorem cw_extend_real {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (cw : CWComplex (univ : Set Y)) {A : Set Y} (ha : IsClosed A)
    {f : Y → ℝ} (cf : ContinuousOn f A) :
    ∃ g : Y → ℝ, Continuous g ∧ EqOn g f A := by
  classical
  let P (y : Y) (z : ℝ) := y ∈ A → z = f y
  suffices ∃ g : Y → ℝ, Continuous g ∧ ∀ y, P y (g y) by
    obtain ⟨g,cg,hg⟩ := this
    exact ⟨g,cg,fun y hy => hg y hy⟩
  apply cw_section cw ⟨0⟩ P
  intro n i v cv hv
  let b : Prism.Disk n → Y := fun z => cw.map n i z.val
  have cb : Continuous b := (cw.continuousOn n i).domRestrict
  let B := b ⁻¹' A
  let S := {x : Prism.Disk n | x.val ∈ sphere 0 1}
  have hB : IsClosed B := ha.preimage cb
  have hS : IsClosed S := isClosed_sphere.preimage continuous_subtypeVal
  let w (x : Prism.Disk n) := if h : x ∈ S then v ⟨x.val,h⟩ else f (b x)
  have bound (x : Prism.Disk n) (hx : x ∈ S) : w x = v ⟨x.val,hx⟩ := by
    exact dite_eq_left hx
  have prescribed (x : Prism.Disk n) (hx : x ∈ B) : w x = f (b x) := by
    by_cases hs : x ∈ S
    · exact (bound _ hs).trans (hv ⟨x.val,hs⟩ hx)
    · exact dite_eq_right hs
  have cs : ContinuousOn w S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : S → Prism.Rim n := fun z => ⟨z.val.val,z.property⟩
    have cj : Continuous j := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact (cv.comp cj).congr fun z => (bound z.val z.property).symm
  have cp : ContinuousOn w B := (cf.comp cb.continuousOn (fun _ h => h)).congr
    (fun x hx => prescribed x hx)
  let u : C(↥(S ∪ B),ℝ) := ⟨_,(cs.union_of_isClosed cp hS hB).domRestrict⟩
  obtain ⟨g,hg⟩ := u.exists_extension' (hS.union hB).isClosedEmbedding_subtypeVal
  have eg (x : Prism.Disk n) (hx : x ∈ S ∪ B) : g x = w x := congrFun hg ⟨x,hx⟩
  exact ⟨g,g.continuous,fun z => (eg _ (.inl z.property)).trans (bound _ z.property),
    fun z hz => (eg _ (.inr hz)).trans (prescribed _ hz)⟩

theorem Stage.separate {G : Type} [Group G] {m n : ℕ}
    (X : Stage G m n) {x y : X.E} (ne : x ≠ y) :
    ∃ f : X.E → ℝ, Continuous f ∧ f x ≠ f y := by
  classical
  let f : X.E → ℝ := fun z => if z = x then 0 else 1
  have ca : ContinuousOn f ({x} ∪ {y}) :=
    (continuousOn_singleton _ _).union_of_isClosed (continuousOn_singleton _ _)
      isClosed_singleton isClosed_singleton
  obtain ⟨g,cg,hg⟩ := cw_extend_real X.cw (isClosed_singleton.union isClosed_singleton) ca
  refine ⟨g,cg,?_⟩
  rw [hg (show x ∈ ({x} ∪ {y} : Set X.E) from .inl rfl),
    hg (show y ∈ ({x} ∪ {y} : Set X.E) from .inr rfl)]
  simp [f,ne.symm]

end
end Schesler
