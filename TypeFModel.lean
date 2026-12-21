module

public import FIndex

@[expose] public section


open Metric Topology Set Function
namespace Schesler

/-- A free action on a sufficiently connected CW complex suffices. Only
the cell orbit counts up to the specified dimension enter the proof. -/
theorem typeF_of_partial_model (G Y : Type) [Group G] [TopologicalSpace Y] [T2Space Y]
    (cw : CWComplex (univ : Set Y)) (r : G → Y → Y) (m : ℕ) (ne : Nonempty Y)
    (hr : (∀ y, r 1 y = y) ∧ (∀ a b y, r (a*b) y = r a (r b y)) ∧
      (∀ a, Continuous (r a)) ∧ (∀ a y, r a y = y → a = 1) ∧
      (∀ a n (i : cw.cell n), ∃ j : cw.cell n, ∀ x ∈ closedBall 0 1,
        r a (cw.map n i x) = cw.map n j x) ∧
      (∀ n ≤ m, Few (fun i j : cw.cell n => ∃ a, ∀ x ∈ closedBall 0 1,
        r a (cw.map n i x) = cw.map n j x)))
    (hf : Fills m (univ : Set Y) univ) : TypeF G m := by
  obtain ⟨h1,hm,hc,hs,ht,ho⟩ := hr
  have hk := proper_of_free_cells cw r h1 hm hc hs ht
  apply Stage.typeF_of_finite_attach
  intro n hn X hX
  obtain ⟨d,s,ns,ds,h⟩ := skeleton_action cw r (n+1)
    ⟨h1,hm,hc,hs,hk,ht,fun k e => ho k (e.trans hn)⟩ ne
  have fs : FiniteSigmaModel G (n+1) :=
    ⟨_,inferInstance,inferInstance,d,s,ns,ds,
      skeleton_fills_of cw _ ne (fun i hi => hf i (hi.trans_le hn)),h⟩
  have hi : (MonoidHom.id G).range.index ≠ 0 := by
    rw [MonoidHom.range_eq_top.mpr (fun x => ⟨x,rfl⟩), Subgroup.index_top]
    exact one_ne_zero
  obtain ⟨A,ha,f,cf,p⟩ := finite_attach_model (MonoidHom.id G) injective_id hi fs
    (X.finite_action hn.le) X.dim X.ne hX
  exact ⟨A,ha,f,cf,fun Z e => p Z.E Z.r Z.cont e.incl e.emb.continuous e.emb e.equiv⟩

theorem typeF_of_model (G Y : Type) [Group G] [TopologicalSpace Y] [T2Space Y]
    (cw : CWComplex (univ : Set Y)) (r : G → Y → Y) (m : ℕ) (ne : Nonempty Y)
    (fc : FiniteCellAction G cw r) (hf : Fills m (univ : Set Y) univ) : TypeF G m :=
  typeF_of_partial_model G Y cw r m ne
    ⟨fc.1,fc.2.1,fc.2.2.1,fc.2.2.2.1,fc.2.2.2.2.2.1,fun n _ => fc.2.2.2.2.2.2 n⟩ hf

theorem typeF_iff_model (G : Type) [Group G] (m : ℕ) :
    TypeF G m ↔ FiniteSigmaModel G m := by
  refine ⟨TypeF.finiteSigmaModel,?_⟩
  rintro ⟨Y,t,t2,cw,r,ne,_,hf,hr⟩
  exact typeF_of_model G Y cw r m ne hr hf

end Schesler
