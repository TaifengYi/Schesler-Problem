module

public import StageBase
public import UnionData
public import ActionCriterion
public import SkeletonFills
public import CWContractible

@[expose] public section


open Function Topology Metric Set
namespace Schesler.Stage

variable {G : Type} [Group G] {m : ℕ}

/-- Every map from a sphere into the union lands in some finite stage.
Choosing a possibly larger stage makes its connectivity sufficient for
filling this sphere. -/
theorem union_fills (X : ∀ n : ℕ, Stage G m n) (h : ∀ n, (X n).Good)
    (U : UnionData X) (a : ℕ) : Fills a (univ : Set U.E) univ := by
  let : CWComplex (univ : Set U.E) := U.cw
  intro k _ f cf _
  obtain ⟨N,hN⟩ := Lowering.bounded_dimension U.cw (isCompact_range cf)
  let b := max N (k+1)
  have hs : range f ⊆ range (U.inc b) := by
    rw [U.sk]
    exact hN.trans (CWComplex.skeleton_mono (C := (univ : Set U.E))
      (ENat.natCast_le_natCast.mpr (le_max_left _ _)))
  have lift (x) : ∃ y, U.inc b y = f x := hs (mem_range_self x)
  choose v hv using lift
  have cv : Continuous v := (U.emb b).isEmbedding.continuous_iff.mpr (by
    rw [show U.inc b ∘ v = f from funext hv]
    exact cf)
  obtain ⟨y,H,ch,h0,h1,_⟩ := h b k (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))
    v cv (fun _ => mem_univ _)
  refine ⟨U.inc b y,U.inc b ∘ H,(U.emb b).continuous.comp ch,?_,?_,fun _ => mem_univ _⟩
  · intro x
    rw [comp_apply,h0,hv]
  · intro x
    rw [comp_apply,h1]

/-- A tower of successively connected stages with stable skeleta gives
a genuine classifying space with the required finite low-dimensional cells. -/
theorem typeF_of_union (X : ∀ n : ℕ, Stage G m n) (h : ∀ n, (X n).Good) (U : UnionData X) :
    TypeF G m := by
  have hne : Nonempty U.E := (X 0).ne.map (U.inc 0)
  have hcon := contractible_of_fills U.cw hne (union_fills X h U)
  exact (typeF_iff_action G m).mpr ⟨U.E,U.top,U.t2,hcon,U.cw,U.r,U.one,U.mul,U.cont,U.free,
    proper_of_free_cells U.cw U.r U.one U.mul U.cont U.free U.cells,U.cells,U.few⟩

end Schesler.Stage
