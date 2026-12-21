module

public import UnionData
public import StageSeparate

@[expose] public section


/-!
The union of a sequence of free cellular actions with fixed lower skeleta.
The topology is the weak topology of the stages. Closed embeddings ensure
that the characteristic maps remain embeddings on the open balls.
-/
namespace Schesler.Stage
open Metric Topology Set Function
noncomputable section
variable {G : Type} [Group G] {m : ℕ} (X : ∀ n : ℕ, Stage G m n)
    (s : ∀ n, (X n).Step (X (n+1)))

namespace Tower
variable {i j k l : ℕ}

/-- The composite of the inclusions between two stages. -/
def up (h : i ≤ j) (x : (X i).E) : (X j).E :=
  Nat.leRec (motive := fun j _ => (X j).E) x (fun {j} _ => (s j).incl) h

@[simp] theorem up_id (x : (X i).E) : up X s le_rfl x = x := by
  unfold up
  rw [Nat.leRec_self]

theorem up_succ (h : i ≤ j) (x : (X i).E) : up X s (Nat.le_succ_of_le h) x =
    (s j).incl (up X s h x) := by
  unfold up
  rw [Nat.leRec_succ _ _ h]

theorem up_mul (a : i ≤ j) (b : j ≤ k) (x : (X i).E) :
    up X s (a.trans b) x = up X s b (up X s a x) := by
  induction b with
  | refl => rw [up_id]
  | @step k h ih => rw [up_succ X s (a.trans h),up_succ X s h,ih]

theorem up_emb (h : i ≤ j) : IsClosedEmbedding (up X s h) := by
  induction h with
  | refl =>
    rw [show up X s (le_refl i) = id by ext x; exact up_id X s x]
    exact IsClosedEmbedding.id
  | @step j h ih =>
    rw [show up X s (Nat.le_succ_of_le h) = (s j).incl ∘ up X s h from funext (up_succ X s h)]
    exact (s j).emb.comp ih

theorem up_equiv (h : i ≤ j) (g : G) (x : (X i).E) :
    up X s h ((X i).r g x) = (X j).r g (up X s h x) := by
  induction h with
  | refl => simp
  | @step j h ih => rw [up_succ X s h,up_succ X s h,ih,(s j).equiv]

def rel : Setoid (Σ i, (X i).E) where
  r a b := ∃ k, ∃ ha : a.1 ≤ k, ∃ hb : b.1 ≤ k, up X s ha a.2 = up X s hb b.2
  iseqv := by
    refine ⟨fun a => ⟨_,le_rfl,le_rfl,rfl⟩,?_,?_⟩
    · rintro a b ⟨k,ha,hb,e⟩
      exact ⟨k,hb,ha,e.symm⟩
    · rintro a b c ⟨k,ha,hb,e⟩ ⟨l,hb',hc,f⟩
      have h := le_max_left k l
      have h' := le_max_right k l
      refine ⟨max k l,ha.trans h,hc.trans h',?_⟩
      rw [up_mul X s ha h,up_mul X s hc h',e,← f,← up_mul,← up_mul]

def Space := Quotient (rel X s)
def inc (n : ℕ) (x : (X n).E) : Space X s := @Quotient.mk _ (rel X s) ⟨n,x⟩

theorem rep (z : Space X s) : ∃ n, ∃ x, z = inc X s n x := by
  induction z using Quotient.inductionOn with
  | _ a => exact ⟨a.1,a.2,rfl⟩

theorem inc_up (h : i ≤ j) (x : (X i).E) : inc X s j (up X s h x) = inc X s i x :=
  Quotient.sound ⟨j,le_rfl,h,up_id X s _⟩

theorem inc_inj (i : ℕ) : Injective (inc X s i) := by
  intro x y he
  obtain ⟨k,hx,_,e⟩ := Quotient.exact (s := rel X s) he
  exact (up_emb X s hx).injective e

theorem range_mono (h : i ≤ j) : range (inc X s i) ⊆ range (inc X s j) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,inc_up X s h x⟩

instance : TopologicalSpace (Space X s) :=
  ⨆ i, TopologicalSpace.coinduced (inc X s i) (X i).top

theorem cont {Z : Type} [TopologicalSpace Z] {f : Space X s → Z}
    (h : ∀ n, Continuous (f ∘ inc X s n)) : Continuous f :=
  continuous_iSup_dom.mpr fun n => continuous_coinduced_dom.mpr (h n)

theorem inc_cont (i) : Continuous (inc X s i) :=
  continuous_iSup_rng (i := i) continuous_coinduced_rng

theorem inc_emb (i) : IsClosedEmbedding (inc X s i) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (inc_cont X s i)
    (inc_inj X s i) ?_
  intro A hA
  apply isClosed_iSup_iff.mpr
  intro j
  apply isClosed_coinduced.mpr
  rcases le_total i j with h|h
  · have e : inc X s j ⁻¹' (inc X s i '' A) = up X s h '' A := by
      rw [show inc X s i = inc X s j ∘ up X s h from (funext (inc_up X s h)).symm,
        Set.image_comp,preimage_image_eq _ (inc_inj X s j)]
    rw [e]
    exact (up_emb X s h).isClosedMap A hA
  · rw [show inc X s j = inc X s i ∘ up X s h from (funext (inc_up X s h)).symm,
      Set.preimage_comp,preimage_image_eq _ (inc_inj X s i)]
    exact hA.preimage (up_emb X s h).continuous

/-- Extend a continuous function from one stage to the entire union. -/
theorem extend (u : (X i).E → ℝ) (hu : Continuous u) :
    ∃ v : Space X s → ℝ, Continuous v ∧ ∀ x, v (inc X s i x) = u x := by
  classical
  let F : ∀ n, i ≤ n → C((X n).E,ℝ) := fun _ h =>
    Nat.leRec (motive := fun j _ => C((X j).E,ℝ)) ⟨u,hu⟩ (fun {j} _ f =>
      ⟨((s j).extend _ f.continuous).choose, ((s j).extend _ f.continuous).choose_spec.1⟩) h
  have ext (n) (h : i ≤ n) (x : (X n).E) :
      F _ (Nat.le_succ_of_le h) ((s n).incl x) = F n h x := by
    unfold F
    rw [Nat.leRec_succ _ _ h]
    exact ((s n).extend _ (F n h).continuous).choose_spec.2 x
  have compat {j k} (a : i ≤ j) (b : j ≤ k) (x : (X j).E) :
      F _ (a.trans b) (up X s b x) = F _ a x := by
    induction b with
    | refl => rw [up_id]
    | @step k h ih => rw [up_succ X s h, ext k (a.trans h), ih]
  let f (a : Σ i, (X i).E) :=
    F (max i a.1) (le_max_left _ _) (up X s (le_max_right _ _) a.2)
  have agree (a : Σ i, (X i).E) {n} (hi : i ≤ n) (ha : a.1 ≤ n) :
      f a = F _ hi (up X s ha a.2) := by
    unfold f
    rw [← compat (le_max_left i a.1) (max_le hi ha), ← up_mul]
  have wf : ∀ a b, (rel X s).r a b → f a = f b := by
    rintro a b ⟨k,ha,hb,he⟩
    have h := le_max_left i k
    have h' := le_max_right i k
    rw [agree a h (ha.trans h'),agree b h (hb.trans h'),up_mul X s ha h',
      up_mul X s hb h',he]
  refine ⟨Quotient.lift (s := rel X s) f wf,cont X s (fun n => ?_), fun x => ?_⟩
  · exact (F _ (le_max_left i n)).continuous.comp (up_emb X s (le_max_right i n)).continuous
  · change f ⟨i,x⟩ = u x
    rw [agree _ le_rfl (le_refl i),up_id]
    unfold F
    rw [Nat.leRec_self]
    rfl

theorem hausdorff
    (sep : ∀ i (x y : (X i).E), x ≠ y → ∃ u : (X i).E → ℝ, Continuous u ∧ u x ≠ u y) :
    T2Space (Space X s) := by
  rw [t2Space_iff]
  intro a b hab
  obtain ⟨i,x,rfl⟩ := rep X s a
  obtain ⟨j,y,rfl⟩ := rep X s b
  rw [← inc_up X s (le_max_left i j) x, ← inc_up X s (le_max_right i j) y] at hab ⊢
  obtain ⟨u,hu,he⟩ := sep _ _ _ (ne_of_apply_ne _ hab)
  obtain ⟨v,hv,hvu⟩ := extend X s u hu
  obtain ⟨U,V,hU,hV,hx,hy,h⟩ := t2_separation he
  refine ⟨v ⁻¹' U,v ⁻¹' V,hU.preimage hv,hV.preimage hv,?_,?_,h.preimage v⟩
  · rwa [mem_preimage,hvu]
  · rwa [mem_preimage,hvu]

/-- Every n-cell at a later stage is represented uniquely at stage n. -/
def transfer (h : i ≤ j) : (X i).cw.cell i ≃ (X j).cw.cell i :=
  Nat.leRec (motive := fun j _ => (X i).cw.cell i ≃ (X j).cw.cell i)
    (Equiv.refl _) (fun {j} h e => e.trans ((s j).cells i h)) h

theorem inc_cell (h : i ≤ j) (a : (X i).cw.cell i) (z : Fin i → ℝ) (hz : z ∈ closedBall 0 1) :
    inc X s j ((X j).cw.map i (transfer X s h a) z) =
      inc X s i ((X i).cw.map i a z) := by
  induction h with
  | refl => unfold transfer; rw [Nat.leRec_self]; rfl
  | @step j h ih =>
    have et : transfer X s (Nat.le_succ_of_le h) =
        (transfer X s h).trans ((s j).cells i h) := by
      unfold transfer
      rw [Nat.leRec_succ _ _ h]
    rw [et,Equiv.trans_apply,← (s j).chart i h _ _ hz]
    have es (x : (X j).E) : inc X s (j+1) ((s j).incl x) = inc X s j x := by
      have t := inc_up X s (Nat.le_succ j) x
      rw [up_succ X s (le_refl j),up_id] at t
      exact t
    rw [es,ih]

attribute [local instance] Stage.ne Stage.cw
open Topology.CWComplex

abbrev Cell (n : ℕ) := (X n).cw.cell n

def chart (n : ℕ) (a : Cell X n) : PartialEquiv (Fin n → ℝ) (Space X s) where
  toFun := inc X s n ∘ (X n).cw.map n a
  invFun := ((X n).cw.map n a).symm ∘ invFun (inc X s n)
  source := ((X n).cw.map n a).source
  target := inc X s n '' ((X n).cw.map n a).target
  map_source' := fun _ hx => ⟨_,((X n).cw.map n a).map_source hx,rfl⟩
  map_target' := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [comp_apply,leftInverse_invFun (inc_inj X s n) x] using
      ((X n).cw.map n a).map_target hx
  left_inv' := by
    intro x hx
    simp only [comp_apply,leftInverse_invFun (inc_inj X s n) _,((X n).cw.map n a).left_inv hx]
  right_inv' := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [comp_apply,leftInverse_invFun (inc_inj X s n) x,((X n).cw.map n a).right_inv hx]

theorem disjoint_charts {a : Cell X i} {b : Cell X j}
    (h : (⟨i,a⟩ : Σ n, Cell X n) ≠ ⟨j,b⟩) :
    Disjoint (chart X s i a '' ball 0 1) (chart X s j b '' ball 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
  let n := max i j
  have hi : i ≤ n := le_max_left _ _
  have hj : j ≤ n := le_max_right _ _
  have he := (inc_inj X s n) ((inc_cell X s hj b y (ball_subset_closedBall hy)).trans
    (hxy.trans (inc_cell X s hi a x (ball_subset_closedBall hx)).symm))
  have e := eq_of_not_disjoint_openCell (C := (univ : Set (X n).E))
    (j := transfer X s hi a) (i := transfer X s hj b)
    (not_disjoint_iff.mpr ⟨_,⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩)
  have hij : i = j := congrArg Sigma.fst e
  subst j
  have ea := (transfer X s hi).injective (sigma_mk_injective e)
  exact h (congrArg (Sigma.mk i) ea)

theorem lift_old (n k : ℕ) (a : (X n).cw.cell k) :
    ∃ b : Cell X k, ∀ z ∈ closedBall 0 1,
      inc X s n ((X n).cw.map k a z) = chart X s k b z := by
  have hk : k ≤ n := le_of_not_gt fun h => ((X n).dim k h).false a
  obtain ⟨b,rfl⟩ := (transfer X s hk).surjective a
  exact ⟨b,inc_cell X s hk b⟩

@[instance_reducible]
def complex : CWComplex (univ : Set (Space X s)) where
  cell := Cell X
  map := chart X s
  source_eq n a := (X n).cw.source_eq n a
  continuousOn n a := (inc_cont X s n).comp_continuousOn ((X n).cw.continuousOn n a)
  continuousOn_symm n a := by
    have ci : ContinuousOn (invFun (inc X s n)) (inc X s n '' ((X n).cw.map n a).target) := by
      apply (inc_emb X s n).toIsEmbedding.continuousOn_iff.mpr
      apply continuousOn_id.congr
      rintro _ ⟨x,_,rfl⟩
      exact invFun_eq ⟨x,rfl⟩
    refine ((X n).cw.continuousOn_symm n a).comp ci ?_
    rintro _ ⟨x,hx,rfl⟩
    rwa [leftInverse_invFun (inc_inj X s n) x]
  pairwiseDisjoint' := fun _ _ _ _ h => disjoint_charts X s h
  mapsTo' := by
    classical
    intro n a
    obtain ⟨F,hF⟩ := (X n).cw.mapsTo' n a
    choose b hb using lift_old X s n
    refine ⟨fun k => (F k).image (b k),fun z hz => ?_⟩
    obtain ⟨k,hk,i,hi,w,hw,he⟩ := by simpa only [mem_iUnion,exists_prop,mem_image] using hF hz
    exact mem_iUnion₂.mpr ⟨k,hk,mem_iUnion₂.mpr ⟨b k i,Finset.mem_image_of_mem _ hi,
      w,hw,(hb k i w hw).symm.trans (congrArg (inc X s n) he)⟩⟩
  closed' := by
    intro A _ hA
    apply isClosed_iSup_iff.mpr
    intro n
    apply isClosed_coinduced.mpr
    apply (X n).cw.closed' _ (subset_univ _)
    intro k a
    obtain ⟨b,hb⟩ := lift_old X s n k a
    have eq : chart X s k b '' closedBall 0 1 =
        inc X s n '' ((X n).cw.map k a '' closedBall 0 1) := by
      rw [image_image]
      exact image_congr fun z hz => (hb z hz).symm
    have h := (hA k b).preimage (inc_cont X s n)
    rw [eq,preimage_inter,preimage_image_eq _ (inc_inj X s n)] at h
    exact h
  union' := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n,x,rfl⟩ := rep X s y
    have hx : x ∈ (univ : Set (X n).E) := trivial
    rw [← (X n).cw.union'] at hx
    obtain ⟨k,a,z,hz,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨b,hb⟩ := lift_old X s n k a
    exact mem_iUnion₂.mpr ⟨k,b,_,hz,(hb _ hz).symm⟩

def run (g : G) : Space X s → Space X s :=
  Quotient.lift (s := rel X s) (fun a => inc X s a.1 ((X a.1).r g a.2)) (by
    rintro a b ⟨n,ha,hb,e⟩
    rw [← inc_up X s ha,← inc_up X s hb,up_equiv,up_equiv,e])

theorem run_inc (g : G) (n : ℕ) (x : (X n).E) :
    run X s g (inc X s n x) = inc X s n ((X n).r g x) := rfl

instance t2 : T2Space (Space X s) :=
  hausdorff X s fun n _ _ => (X n).separate

attribute [local instance] complex

theorem range_eq (n : ℕ) : range (inc X s n) =
    (skeleton (univ : Set (Space X s)) (n : ℕ∞) : Set (Space X s)) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    have hx : x ∈ (univ : Set (X n).E) := trivial
    rw [← iUnion_openCell_eq_complex (C := (univ : Set (X n).E))] at hx
    obtain ⟨k,a,w,hw,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨b,hb⟩ := lift_old X s n k a
    have hk : k ≤ n := le_of_not_gt fun h => ((X n).dim k h).false a
    exact mem_skeleton_iff.mpr ⟨k,ENat.natCast_le_natCast.mpr hk,b,w,hw,
      (hb w (ball_subset_closedBall hw)).symm⟩
  · intro h
    obtain ⟨k,hk,b,w,_,rfl⟩ := mem_skeleton_iff.mp h
    exact range_mono X s (ENat.natCast_le_natCast.mp hk)
      ⟨(X k).cw.map k b w,rfl⟩

end Tower
open Tower

include s in
/-- The weak union has exactly the prescribed skeleta, is Hausdorff, and
inherits the free cellular action and its orbit bounds. -/
theorem toUnion : Nonempty (UnionData X) := by
  refine ⟨{ E := Space X s, cw := complex X s, r := run X s
            one := ?_, mul := ?_, cont := ?_, free := ?_, cells := ?_, few := ?_
            inc := inc X s, emb := inc_emb X s, sk := range_eq X s }⟩
  · intro z
    obtain ⟨n,x,rfl⟩ := rep X s z
    rw [run_inc,(X n).one]
  · intro g h z
    obtain ⟨n,x,rfl⟩ := rep X s z
    rw [run_inc,run_inc,run_inc,(X n).mul]
  · exact fun g => Tower.cont X s (fun n => (inc_cont X s n).comp ((X n).cont g))
  · intro g z
    obtain ⟨n,x,rfl⟩ := rep X s z
    exact fun h => (X n).free g x (inc_inj X s n h)
  · intro g k a
    obtain ⟨b,hb⟩ := (X k).cells g k a
    exact ⟨b,fun z hz => congrArg (inc X s k) (hb z hz)⟩
  · intro k hk
    obtain ⟨p,c,hc⟩ := (X k).few k hk
    refine ⟨p,c,fun a b e => ?_⟩
    obtain ⟨g,hg⟩ := hc a b e
    exact ⟨g,fun z hz => congrArg (inc X s k) (hg z hz)⟩
end
end Schesler.Stage
