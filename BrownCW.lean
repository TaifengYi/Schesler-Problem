/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownForest
public import BrownSupport
public import BrownStar
public import BrownDelete
public import CWContractible
public import TypeFModel

@[expose] public section


open Function Topology Metric Schesler.FlagSpace

namespace Schesler.DyadicAction.Forest
noncomputable section
namespace Stein

variable {d : ℕ}

/-- Resolve ties by a fixed well-order of the evaluation parameters. -/
structure Index (d : ℕ) where
  i : Fin d
  k : ℕ
  t : I

open Classical in
instance : LinearOrder (Index d) := linearOrderOfSTO WellOrderingRel

instance : WellFoundedLT (Index d) :=
  IsWellOrder.wf (r := WellOrderingRel)

structure Point (d : ℕ) where
  val : Power d

def profile (x : Point d) (p : Index d) : D :=
  match (x.val p.i).leaves[p.k]? with
  | none => 0
  | some c => c p.t

def code (x : Point d) : Lex (Lex (Fin d → ℕ) × Lex (Index d → D)) :=
  toLex (toLex (fun i => height (x.val i)), toLex (profile x))

theorem point_ext {x y : Point d} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

theorem code_inj : Injective (@code d) := by
  intro x y e
  obtain ⟨h,k⟩ := Prod.mk.inj (toLex.injective e)
  apply point_ext
  funext i
  apply leaves_injective
  refine List.ext_getElem (congrFun (toLex.injective h) i) ?_
  intro j hx hy
  funext t
  have a := congrFun (toLex.injective k) ⟨i,j,t⟩
  simp only [profile,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] at a
  exact a

instance : LinearOrder (Point d) := LinearOrder.lift' code code_inj

def act (g : Fin d → F) (x : Point d) : Point d := ⟨g • x.val⟩

theorem profile_act (g : Fin d → F) (x : Point d) (p : Index d) :
    profile (act g x) p = (g p.i).val (profile x p) := by
  change (match ((x.val p.i).leaves.map ((g p.i).val ∘ ·))[p.k]? with
    | none => (0:D)
    | some c => c p.t) = _
  unfold profile
  rw [List.getElem?_map]
  cases (x.val p.i).leaves[p.k]? with
  | none => exact (fixes_zero _).symm
  | some => rfl

theorem strict_act (g : Fin d → F) : StrictMono (act g) := by
  intro x y h
  change code x < code y at h
  change code (act g x) < code (act g y)
  rw [code,code,Prod.Lex.toLex_lt_toLex] at h ⊢
  have k (x : Point d) : (fun i => height ((act g x).val i)) = (fun i => height (x.val i)) :=
    funext fun i => height_smul _ _
  rw [k,k]
  rcases h with h|⟨hh,i,he,hi⟩
  · exact .inl h
  · right
    refine ⟨hh,i,?_,?_⟩
    · intro j hj
      change profile _ j = profile _ j
      rw [profile_act,profile_act]
      exact congrArg (g j.i).val (he j hj)
    · change profile _ i < profile _ i
      rw [profile_act,profile_act]
      exact (g i.i).val.strictMono hi

def ordered (d : ℕ) : OrderAction (Fin d → F) (Point d) where
  go g := {
    toFun := act g
    invFun := act g⁻¹
    left_inv _ := point_ext (inv_smul_smul _ _)
    right_inv _ := point_ext (smul_inv_smul _ _)
    map_rel_iff' := (strict_act g).le_iff_le }
  unit _ := point_ext (one_smul _ _)
  comp _ _ _ := point_ext (mul_smul _ _ _)

def Refines (x y : Point d) := x.val ≤ y.val
def Parallel (x y : Point d) := ∀ i, Elementary (x.val i) (y.val i)
def Related (x y : Point d) := Parallel x y ∨ Parallel y x
def Bounded (N : ℕ) (x : Point d) := ∀ i, height (x.val i) ≤ N
def AtMost (d N : ℕ) (x y : Point d) := Related x y ∧ Bounded N x ∧ Bounded N y

theorem refines_of_parallel {x y : Point d} (h : Parallel x y) : Refines x y :=
  fun i => elementary_le (h i)

theorem sort_le {x y : Point d} (h : Refines x y) : x ≤ y := by
  by_contra! e
  change code y < code x at e
  rw [code,code,Prod.Lex.toLex_lt_toLex] at e
  rcases e with ⟨i,_,hi⟩|⟨he,_⟩
  · exact (length_le (h i)).not_gt hi
  · have he' : x = y := point_ext (funext fun i =>
      leaves_injective (eq_of_length (h i) (congrFun (toLex.injective he) i).le))
    subst y
    exact (lt_irrefl _ ‹toLex _ < toLex _›)

theorem relation_mono {x y : Point d} (h : Related x y) (k : x ≤ y) : Refines x y := by
  rcases h with h|h
  · exact refines_of_parallel h
  · have e := le_antisymm k (sort_le (refines_of_parallel h))
    rw [e]
    exact le_rfl

theorem parallel_act (g : Fin d → F) {x y : Point d} (h : Parallel x y) :
    Parallel (act g x) (act g y) := by
  intro i
  obtain ⟨w,p,e⟩ := h i
  exact ⟨w,_,(expandAt_smul w _ p (g i)).trans (congrArg (g i • ·) e)⟩

theorem related_act (g : Fin d → F) (x y : Point d) :
    Related ((ordered d).go g x) ((ordered d).go g y) ↔ Related x y := by
  have h (g : Fin d → F) (x y : Point d) (h : Related x y) :
      Related ((ordered d).go g x) ((ordered d).go g y) :=
    Or.imp (parallel_act g) (parallel_act g) h
  refine ⟨fun k => ?_,h g x y⟩
  have a := h g⁻¹ _ _ k
  rwa [← (ordered d).comp,← (ordered d).comp,inv_mul_cancel,
    (ordered d).unit,(ordered d).unit] at a

theorem atMost_act (d N : ℕ) (g : Fin d → F) (x y : Point d) :
    AtMost d N ((ordered d).go g x) ((ordered d).go g y) ↔ AtMost d N x y := by
  have h (x : Point d) : Bounded N ((ordered d).go g x) ↔ Bounded N x :=
    forall_congr' fun i => by change height (g i • x.val i) ≤ N ↔ _;rw [height_smul]
  rw [AtMost,AtMost,related_act,h,h]

theorem level_orbits (d N n : ℕ) :
    Few (fun s t : FlagCell (AtMost d N) n =>
      ∃ g : Fin d → F, ∀ i, (ordered d).go g (s.val i) = t.val i) := by
  let C (s : FlagCell (AtMost d N) n) : Chain d N n :=
    ⟨fun j => (s.val j).val,fun i j h => relation_mono (s.property i j).1
      (s.val.monotone h),fun i => (s.property i i).2.1⟩
  obtain ⟨k,c,hc⟩ := chain_orbits d N n
  refine ⟨k,c ∘ C,fun x y h => ?_⟩
  obtain ⟨g,hg⟩ := hc _ _ h
  exact ⟨g,fun i => point_ext (hg i)⟩

theorem level_free {N : ℕ} (g : Fin d → F) (x : Realization (AtMost d N))
    (h : move (ordered d) (atMost_act d N) g x = x) : g = 1 := by
  obtain ⟨n,s,z,hz,rfl⟩ := every_open_cell x
  rw [move_disk _ _ _ _ _ (mem_closedBall_zero_iff.mpr hz.le)] at h
  have hs := congrArg supp h
  rw [supp_disk _ hz,supp_disk _ hz] at hs
  have he : Sigma.mk n (moveCell (ordered d) (atMost_act d N) g s) = Sigma.mk n s :=
    face_injective hs
  have e := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  exact power_free g (s.val 0).val (congrArg (fun u : FlagCell (AtMost d N) n =>
    (u.val 0).val) e)

theorem level_action (d N : ℕ) :
    FiniteCellAction (Fin d → F) (complex (AtMost d N))
      (move (ordered d) (atMost_act d N)) := by
  let A := cellularAction (ordered d) (atMost_act d N)
  exact ⟨A.unit,A.mul,A.cont,level_free,
    proper_of_free_cells _ A.run A.unit A.mul A.cont level_free A.cellular,A.cellular,
    fun n => orbits _ (atMost_act _ _) (level_orbits d N n)⟩

theorem elementary_refl (x : Vertex) : Elementary x x := by
  have h (l : Row) : lay (List.replicate l.length false) l = l := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [List.replicate_succ,lay,ih]
  exact ⟨_,List.length_replicate,leaves_injective (h x.leaves)⟩

theorem parallel_refl (x : Point d) : Parallel x x := fun _ => elementary_refl _

def base (d : ℕ) : Point d := ⟨fun _ => topLeaf 1⟩

theorem level_nonempty (d : ℕ) {N : ℕ} (h : 0 < N) : Nonempty (Realization (AtMost d N)) :=
  ⟨vertex (base d) ⟨.inl (parallel_refl _),fun _ => h,fun _ => h⟩⟩

theorem finite_of_level {N m : ℕ} (h : 0 < N)
    (hf : Fills m (Set.univ : Set (Realization (AtMost d N))) Set.univ) :
    TypeF (Fin d → F) m :=
  typeF_of_model _ _ _ _ _ (level_nonempty _ h) (level_action _ _) hf

theorem elementary_between {a b c : Vertex} (e : Elementary a c)
    (h : a ≤ b) (k : b ≤ c) : Elementary a b := by
  obtain ⟨w,p,rfl⟩ := e
  obtain ⟨v,hv,he⟩ := between_lay (ordered_vertex a) h p k
  exact ⟨_,hv,leaves_injective he⟩

theorem elementary_tail {a b c : Vertex} (e : Elementary a c)
    (h : a ≤ b) (k : b ≤ c) : Elementary b c := by
  obtain ⟨v,q,rfl⟩ := elementary_between e h k
  obtain ⟨w,p,rfl⟩ := e
  have aux {r : Row} {v w : Word} (q : v.length = r.length) (p : w.length = r.length)
      (ho : Ordered r) (e : Expands (lay v r) (lay w r)) :
      ∃ u : Word, u.length = (lay v r).length ∧ lay u (lay v r) = lay w r := by
    induction r generalizing v w with
    | nil =>
      obtain rfl : v = [] := List.length_eq_zero_iff.mp q
      obtain rfl : w = [] := List.length_eq_zero_iff.mp p
      exact ⟨[],rfl,rfl⟩
    | cons x r ih =>
      have hr : Ordered r := by cases ho with | cons _ _ h => exact h
      cases v with
      | nil => simp at q
      | cons l v =>
        cases w with
        | nil => simp at p
        | cons m w =>
          simp only [List.length_cons,Nat.succ.injEq] at p q
          rw [lay_cons,lay_cons] at e
          obtain ⟨h₁,h₂⟩ := compare_parts ho (piece_expands l x) (lay_expands q)
            (piece_expands m x) (lay_expands p) e
          obtain ⟨u,hu,he⟩ := ih q p hr h₂
          cases l with
          | false => exact ⟨m :: u,by simp [lay,hu],by cases m <;> simp [lay,he]⟩
          | true =>
            have : m = true := by
              cases m
              · have := (expands_piece_iff _ _ _).mp h₁
                exact (show ¬ true ≤ false by decide).elim this
              · rfl
            subst m
            exact ⟨false :: false :: u,by simp [lay,hu],by simp [lay,he]⟩
  obtain ⟨u,hu,he⟩ := aux q p (ordered_vertex a) k
  exact ⟨_,hu,leaves_injective he⟩

theorem parallel_tail {a b c : Point d} (e : Parallel a c)
    (h : Refines a b) (k : Refines b c) : Parallel b c :=
  fun i => elementary_tail (e i) (h i) (k i)

theorem upper_neighbor {x z : Point d} (h : Refines x z) :
    ∃ y, Parallel x y ∧ Refines y z ∧
      (∀ t, Parallel x t → Refines t z → Refines t y) ∧ (x ≠ z → x < y) := by
  have hi (i : Fin d) : ∃ b, Elementary (x.val i) b ∧ b ≤ z.val i ∧
      (∀ t, Elementary (x.val i) t → t ≤ z.val i → t ≤ b) ∧ (x.val i ≠ z.val i → x.val i < b) := by
    rcases (h i).eq_or_lt with e|e
    · exact ⟨_,elementary_refl _,e.le,fun _ _ ht => ht.trans e.ge,fun ne => (ne e).elim⟩
    obtain ⟨b,⟨l,u,v⟩,g⟩ := ascending_cone e
    refine ⟨b,u,v,fun t ht hy => ?_,fun _ => l⟩
    rcases (elementary_le ht).eq_or_lt with he|he
    · exact he.ge.trans l.le
    · exact g (show t ∈ _ from ⟨he,ht,hy⟩)
  choose y hy using hi
  have he : Parallel x ⟨y⟩ := fun i => (hy i).1
  refine ⟨⟨y⟩,he,fun i => (hy i).2.1,
    fun t ht hz i => (hy i).2.2.1 _ (ht i) (hz i),
    fun hx => lt_of_le_of_ne (sort_le (refines_of_parallel he)) ?_⟩
  intro eq
  apply hx
  apply point_ext
  funext i
  by_contra h'
  exact ((hy i).2.2.2 h').ne (congrArg (fun u => u.val i) eq)

section One
variable {x y z : Point 1}

def rank (x : Point 1) := height (x.val 0)

theorem refines_iff : Refines x y ↔ x.val 0 ≤ y.val 0 :=
  ⟨fun h => h _,fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

theorem rank_mono (h : Refines x y) : rank x ≤ rank y := length_le (h 0)

theorem rank_eq (h : Refines x y) (k : rank y ≤ rank x) : x = y := by
  apply point_ext
  funext i
  rw [Subsingleton.elim i 0]
  exact leaves_injective (eq_of_length (h 0) k)

theorem related_symm (h : Related x y) : Related y x := h.symm

theorem related_refl (x : Point 1) : Related x x := .inl (parallel_refl x)

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

private theorem relabel {f : X → Realization (@Related 1)} (cf : Continuous f)
    (q : Point 1 → Point 1)
    (h : ∀ t, ∀ u ∈ supp (f t), ∀ v ∈ supp (f t), Related (q u) (q v)) :
    ∃ g : X → Realization (@Related 1), Continuous g ∧
      ∀ t, ∀ u ∈ supp (g t), ∃ v ∈ supp (f t), q v = u := by
  obtain ⟨S,hS⟩ := compact_support (isCompact_range cf)
  have sub (t) : supp (f t) ⊆ S := hS _ (Set.mem_range_self t)
  let a (i : S) := q i.val
  let w (t : X) : Weights Related a :=
    ⟨fun i => coeff (f t) i.val,fun _ => coeff_nonneg _ _,by
      rw [Finset.sum_coe_sort,← Finset.sum_subset (sub t) (fun _ _ hv =>
        not_ne_iff.mp (mt (mem_supp _ _).mpr hv))]
      exact sum_supp _,fun i j hi hj => h t _ ((mem_supp _ _).mpr hi) _ ((mem_supp _ _).mpr hj)⟩
  have cw : Continuous w := continuous_param (fun i => (coeff_continuous i.val).comp cf)
  refine ⟨_,continuous_chart.comp cw,?_⟩
  intro t u hu
  obtain ⟨i,hi,hi'⟩ := coeff_source (w t) ((mem_supp _ _).mp hu)
  exact ⟨i.val,(mem_supp _ _).mpr hi',hi⟩

/-- Move the bottom layer of the finite image one step up, using the
maximum initial cube in the chosen past cone. -/
private theorem raise_level {f : X → Realization (@Related 1)} (cf : Continuous f)
    (z : Point 1) (k : ℕ) (hk : k < rank z)
    (h : ∀ t, ∀ v ∈ supp (f t), Refines v z ∧ k ≤ rank v) :
    ∃ (g : X → Realization (@Related 1)) (cg : Continuous g),
      (⟨f,cf⟩ : C(X,_)).Homotopic ⟨g,cg⟩ ∧
      ∀ t, ∀ v ∈ supp (g t), Refines v z ∧ k+1 ≤ rank v := by
  classical
  have aux (v : Point 1) : ∃ u : Point 1,
      (rank v ≠ k → u = v) ∧
      (Refines v z → rank v = k →
        Parallel v u ∧ Refines u z ∧ (∀ t, Parallel v t → Refines t z → Refines t u) ∧
        k < rank u) := by
    by_cases e : Refines v z ∧ rank v = k
    · obtain ⟨u,p,q,r,s⟩ := upper_neighbor e.1
      have hvz : v ≠ z := fun w => hk.ne (e.2.symm.trans (congrArg rank w))
      exact ⟨u,fun h => (h e.2).elim,fun _ _ =>
        ⟨p,q,r,by rw [← e.2]; exact lt_of_not_ge (fun he =>
          (s hvz).ne (rank_eq (refines_of_parallel p) he))⟩⟩
    · exact ⟨v,fun _ => rfl,fun a b => (e ⟨a,b⟩).elim⟩
  choose q hq using aux
  have raise (t) (v) (hv : v ∈ supp (f t)) :
      Parallel v (q v) ∧ Refines (q v) z ∧ k < rank (q v) := by
    obtain ⟨e,he⟩ := h t v hv
    rcases he.eq_or_lt with r|r
    · obtain ⟨p,a,_,b⟩ := (hq v).2 e r.symm
      exact ⟨p,a,b⟩
    · rw [(hq v).1 r.ne']
      exact ⟨parallel_refl _,e,r⟩
  have ordered_pair (t) (a) (ha : a ∈ supp (f t)) (b) (hb : b ∈ supp (f t))
      (e : Parallel a b) :
      Related (q a) b ∧ Related a (q b) ∧ Related (q a) (q b) := by
    by_cases eq : a = b
    · subst b
      have p := (raise t a ha).1
      exact ⟨.inr p,.inl p,related_refl _⟩
    have hab := refines_of_parallel e
    have ht : rank a < rank b := lt_of_not_ge (fun r => eq (rank_eq hab r))
    have hb' : k < rank b := (h t a ha).2.trans_lt ht
    rw [(hq b).1 hb'.ne']
    by_cases k' : rank a = k
    · obtain ⟨p,_,j,_⟩ := (hq a).2 (h t _ ha).1 k'
      have e' := parallel_tail p (refines_of_parallel e) (j b e (h t _ hb).1)
      exact ⟨.inr e',.inl e,.inr e'⟩
    · rw [(hq a).1 k']
      exact ⟨.inl e,.inl e,.inl e⟩
  have pairs (t) (a) (ha : a ∈ supp (f t)) (b) (hb : b ∈ supp (f t)) :
      Related (q a) b ∧ Related (q a) (q b) := by
    rcases pair_of_mem _ ha hb with e|e
    · have u := ordered_pair t a ha b hb e
      exact ⟨u.1,u.2.2⟩
    · have u := ordered_pair t b hb a ha e
      exact ⟨u.2.1.symm,u.2.2.symm⟩
  obtain ⟨g,cg,hg⟩ := relabel cf q (fun t a ha b hb => (pairs t a ha b hb).2)
  obtain ⟨H,cH,e0,e1,_⟩ := blend cf cg (by
    intro t a ha b hb
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact pair_of_mem _ ha hb
    · obtain ⟨b,hb2,rfl⟩ := hg t b hb
      exact (pairs t b hb2 a ha).1.symm
    · obtain ⟨a,ha2,rfl⟩ := hg t a ha
      exact (pairs t a ha2 b hb).1
    · exact pair_of_mem _ ha hb)
  refine ⟨g,cg,⟨⟨⟨H,cH⟩,e0,e1⟩⟩,?_⟩
  intro t v hv
  obtain ⟨a,ha,rfl⟩ := hg t v hv
  exact (raise t a ha).2

/-- Every compact image within a principal ideal contracts inside
that ideal. Each synchronous step raises its minimal occupied height. -/
theorem ambient_null {f : X → Realization (@Related 1)} (cf : Continuous f) :
    (⟨f,cf⟩ : C(X,_)).Nullhomotopic := by
  classical
  obtain ⟨S,hS⟩ := compact_support (isCompact_range cf)
  obtain ⟨a,ha⟩ := (S.image (fun v => v.val 0)).exists_le
  let z : Point 1 := ⟨fun _ => a⟩
  have step (k : ℕ) (hk : k ≤ rank z) :
      ∃ (g : X → Realization (@Related 1)) (cg : Continuous g),
        (⟨f,cf⟩ : C(X,_)).Homotopic ⟨g,cg⟩ ∧
        ∀ t, ∀ v ∈ supp (g t), Refines v z ∧ k ≤ rank v := by
    induction k with
    | zero =>
      refine ⟨f,cf,.refl _,fun t v hv => ⟨refines_iff.mpr ?_,Nat.zero_le _⟩⟩
      exact ha _ (Finset.mem_image_of_mem _ (hS _ (Set.mem_range_self t) hv))
    | succ k ih =>
      obtain ⟨g,cg,hg,eg⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨u,cu,hu,eu⟩ := raise_level cg z k hk eg
      exact ⟨u,cu,hg.trans hu,eu⟩
  obtain ⟨g,cg,hg,eg⟩ := step _ le_rfl
  let c := vertex z (related_refl z)
  have he : (⟨g,cg⟩ : C(X,_)) = ContinuousMap.const X c := by
    apply ContinuousMap.ext
    intro t
    apply FlagSpace.ext
    intro p
    change (g t).eval p = (vertex z (related_refl z)).eval p
    rw [vertex_apply,← eval_supp]
    calc
      _ = ∑ i ∈ supp (g t), coeff (g t) i * p z := Finset.sum_congr rfl
        (fun i hi => congrArg (fun j => coeff (g t) i * p j)
          (rank_eq (eg t i hi).1 (eg t i hi).2))
      _ = _ := by rw [← Finset.sum_mul,sum_supp,one_mul]
  exact ⟨c,he ▸ hg⟩

theorem ambient_fills (m : ℕ) :
    Fills m (Set.univ : Set (Realization (@Related 1))) Set.univ := by
  intro k _ f cf _
  obtain ⟨z,⟨h⟩⟩ := ambient_null cf
  exact ⟨z,h,h.continuous,h.apply_zero,h.apply_one,fun _ => Set.mem_univ _⟩

theorem ambient_contractible : ContractibleSpace (Realization (@Related 1)) :=
  contractible_of_fills (complex _) ⟨vertex _ (related_refl (base 1))⟩ ambient_fills

end One
end Stein
end
end Schesler.DyadicAction.Forest
