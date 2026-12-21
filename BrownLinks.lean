/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownLevels
public import BrownMarks

@[expose] public section


open Function Topology Metric Schesler.FlagSpace Set
namespace Schesler.DyadicAction.Forest.Stein
noncomputable section

variable {r s t : Row} {u v w : Word}

private theorem lay_unique (h : Ordered r) (hu : u.length = r.length)
    (hv : v.length = r.length) (e : lay u r = lay v r) : u = v := by
  have h₁ := (lay_le_iff h hu hv).mp (by rw [e])
  have h₂ := (lay_le_iff h hv hu).mp (by rw [e])
  apply List.ext_getElem (hu.trans hv.symm)
  intro i hi hj
  have a := le_antisymm (h₁ i) (h₂ i)
  simpa [bits,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using a

private theorem no_marks (hw : w.length = r.length) (h : ¬ (marks w).Nonempty) :
    lay w r = r := by
  induction w generalizing r with
  | nil =>
    obtain rfl : r = [] := List.length_eq_zero_iff.mp hw.symm
    rfl
  | cons b w ih =>
    cases b with
    | true => exact (h ⟨_,marks_true _⟩).elim
    | false =>
      cases r with
      | nil => simp at hw
      | cons c r =>
        have e : ¬ (marks w).Nonempty := by
          rintro ⟨n,hn⟩
          exact h ⟨_,(marks_succ _ _).mpr hn⟩
        rw [lay,ih (by simpa using hw) e]

private theorem nontrivial (hw : w.length = r.length) (h : (marks w).Nonempty) :
    r.length < (lay w r).length := by
  rw [lay_length hw,width_eq,← hw]
  have hd : 0 < dim w := by
    clear hw
    induction w with
    | nil => simp [marks_nil] at h
    | cons b w ih =>
      cases b with
      | true => exact Nat.zero_lt_succ _
      | false =>
        obtain ⟨n,hn⟩ := h
        cases n with
        | zero => exact (marks_false _ hn).elim
        | succ n => exact ih ⟨_,(marks_succ _ _).mp hn⟩
  omega

private theorem mono_marks (b : Bool) (h : marks v ⊆ marks w) :
    marks (b :: v) ⊆ marks (b :: w) := by
  intro i hi
  cases b with
  | false =>
    cases i with
    | zero => exact (marks_false _ hi).elim
    | succ i => exact (marks_succ _ _).mpr (h ((marks_succ _ _).mp hi))
  | true =>
    rcases i with _|(_|i)
    · exact marks_true _
    · exact (marks_one _ hi).elim
    · exact (marks_two _ _).mpr (h ((marks_two _ _).mp hi))

private theorem erase_marks (h : marks v ⊆ marks w) :
    marks (false :: false :: v) ⊆ marks (true :: w) := by
  intro i hi
  rcases i with _|(_|i)
  · exact (marks_false _ hi).elim
  · exact (marks_false _ ((marks_succ _ _).mp hi)).elim
  · exact (marks_two _ _).mpr (h ((marks_succ _ _).mp ((marks_succ _ _).mp hi)))

private theorem remaining_marks (h : Ordered r) (hu : u.length = r.length)
    (hw : w.length = r.length) (e : Expands (lay u r) (lay w r)) :
    ∃ v : Word, v.length = (lay u r).length ∧ lay v (lay u r) = lay w r ∧ marks v ⊆ marks w := by
  induction r generalizing u w with
  | nil =>
    obtain rfl : u = [] := List.length_eq_zero_iff.mp hu
    obtain rfl : w = [] := List.length_eq_zero_iff.mp hw
    exact ⟨[],rfl,rfl,Finset.Subset.refl _⟩
  | cons c r ih =>
    have hr : Ordered r := by cases h with | cons _ _ e => exact e
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases w with
      | nil => simp at hw
      | cons b w =>
        simp only [List.length_cons,Nat.succ.injEq] at hu hw
        rw [lay_cons,lay_cons] at e
        obtain ⟨e₁,e₂⟩ := compare_parts h (piece_expands a c) (lay_expands hu)
          (piece_expands b c) (lay_expands hw) e
        obtain ⟨v,hv,k,hm⟩ := ih hr hu hw e₂
        cases a with
        | false =>
          exact ⟨b :: v,by simp [lay,hv],by cases b <;> simp [lay,k],mono_marks _ hm⟩
        | true =>
          have hb : b = true := by
            cases b
            · exact (show ¬ true ≤ false by decide).elim ((expands_piece_iff _ _ _).mp e₁)
            · rfl
          subst b
          exact ⟨false :: false :: v,by simp [lay,hv],by simp [lay,k],erase_marks hm⟩

theorem marks_of_between (hr : Ordered r) (h : Expands r s)
    (hw : w.length = r.length) (hv : v.length = s.length) (e : lay v s = lay w r) :
    marks v ⊆ marks w := by
  have k : Expands s (lay w r) := e ▸ lay_expands hv
  obtain ⟨u,hu,rfl⟩ := between_lay hr h hw k
  obtain ⟨q,hq,eq,mq⟩ := remaining_marks hr hu hw k
  rwa [lay_unique (ordered_expands hr h) hq hv (eq.trans e.symm)] at mq

private theorem empty_of_width (h : width w = 0) : w = [] := by
  rw [width_eq] at h
  exact List.length_eq_zero_iff.mp (by omega)

/-- A submatching prescribes a simultaneous intermediate expansion:
unchanged tiles are left in place and the deleted carets are resolved. -/
private theorem recover_row (hw : w.length = r.length)
    (hk : width v = width w) (h : marks v ⊆ marks w) :
    ∃ s, Expands r s ∧ v.length = s.length ∧ lay v s = lay w r := by
  induction w generalizing r v with
  | nil =>
    obtain rfl : r = [] := List.length_eq_zero_iff.mp hw.symm
    obtain rfl : v = [] := empty_of_width hk
    exact ⟨[],.refl,rfl,rfl⟩
  | cons b w ih =>
    cases r with
    | nil => simp at hw
    | cons c r =>
      simp only [List.length_cons,Nat.succ.injEq] at hw
      cases v with
      | nil => cases b <;> simp [width] at hk
      | cons a v =>
        cases b with
        | false =>
          cases a with
          | true => exact (marks_false _ (h (marks_true _))).elim
          | false =>
            have hm : marks v ⊆ marks w :=
              fun i hi => (marks_succ _ i).mp (h ((marks_succ _ _).mpr hi))
            obtain ⟨s,e,hv,k⟩ := ih hw (Nat.succ.inj hk) hm
            exact ⟨c :: s,cons_expand _ e,by simpa using hv,by simp [lay,k]⟩
        | true =>
          cases a with
          | true =>
            have hm : marks v ⊆ marks w :=
              fun i hi => (marks_two _ i).mp (h ((marks_two _ _).mpr hi))
            obtain ⟨s,e,hv,k⟩ := ih hw (Nat.succ.inj (Nat.succ.inj hk)) hm
            exact ⟨c :: s,cons_expand _ e,by simpa using hv,by simp [lay,k]⟩
          | false =>
            cases v with
            | nil => simp [width] at hk
            | cons a v =>
              cases a with
              | true => exact (marks_one _ (h ((marks_succ _ 0).mpr (marks_true _)))).elim
              | false =>
                have hm : marks v ⊆ marks w := fun i hi =>
                  (marks_two _ i).mp (h ((marks_succ _ _).mpr ((marks_succ _ _).mpr hi)))
                obtain ⟨s,e,hv,k⟩ := ih hw (Nat.succ.inj (Nat.succ.inj hk)) hm
                exact ⟨(c ∘ lo) :: (c ∘ hi) :: s,
                  .head (.first _ _) (cons_expand _ (cons_expand _ e)),
                  by simp [hv],by simp [lay,k]⟩

theorem between_of_marks (hw : w.length = r.length)
    (hv : v.length = s.length) (e : lay v s = lay w r) (h : marks v ⊆ marks w) :
    Expands r s := by
  have hk := (lay_length hv).symm.trans ((congrArg List.length e).trans (lay_length hw))
  obtain ⟨q,hq,hv',eq⟩ := recover_row hw hk h
  have he := lay_injective hv' hv (eq.trans e.symm)
  exact he ▸ hq

/-- A lower vertex is encoded by a matching of adjacent pairs in
the ordered leaves of the top vertex. -/
def Represents (x y : Point 1) (s : Finset ℕ) :=
  ∃ w : Word, w.length = ht y ∧ lay w (y.val 0).leaves = (x.val 0).leaves ∧ marks w = s

def Below (x y : Point 1) := y ≠ x ∧ Parallel y x

variable {x y z : Point 1} {a b : Finset ℕ} {N : ℕ}

theorem represents_order (h : Represents x y a) (k : Represents x z b) :
    Refines y z ↔ b ⊆ a := by
  obtain ⟨w,p,e,rfl⟩ := h
  obtain ⟨v,q,f,rfl⟩ := k
  exact ⟨fun h => marks_of_between (ordered_vertex _) (h 0) p q (f.trans e.symm),
    fun h => refines_iff.mpr (between_of_marks p q (f.trans e.symm) h)⟩

theorem represents_unique (h : Represents x y a) (k : Represents x z a) : y = z :=
  point_ext (le_antisymm ((represents_order h k).mpr (Finset.Subset.refl _))
    ((represents_order k h).mpr (Finset.Subset.refl _)))

theorem below_marked (h : Below x y) :
    ∃ a, Good (ht x - 1) a ∧ Represents x y a := by
  obtain ⟨w,p,hp⟩ := h.2 0
  have e : lay w (y.val 0).leaves = (x.val 0).leaves := congrArg Vertex.leaves hp
  have ne : (marks w).Nonempty := by
    by_contra hn
    have he : y.val 0 = x.val 0 := leaves_injective ((no_marks p hn).symm.trans e)
    exact h.1 (point_ext (funext fun i => by rw [Subsingleton.elim i 0];exact he))
  have eq : width w = ht x := (expandAt_height _ _ p).symm.trans (congrArg height hp)
  exact ⟨marks w,by rw [← eq];exact marks_good ne,w,p,e,rfl⟩

theorem marked_below (x : Point 1) (h : Good (ht x - 1) a) :
    ∃ y, Below x y ∧ Represents x y a := by
  obtain ⟨w,hw,e⟩ := marks_surj h
  have hn : 0 < ht x := height_pos _
  have p : width w = ht x := by omega
  obtain ⟨c,⟨q,hq⟩,_⟩ := contract_unique w (x.val 0) p
  let y : Point 1 := ⟨fun _ => c⟩
  have eq : lay w c.leaves = (x.val 0).leaves := congrArg Vertex.leaves hq
  have ne : y ≠ x := by
    have h' := nontrivial q (show (marks w).Nonempty by rw [e];exact h.1)
    rw [eq] at h'
    exact fun k => h'.ne (congrArg ht k)
  have he : Parallel y x := by
    intro i
    rw [Subsingleton.elim i 0]
    exact ⟨w,q,hq⟩
  exact ⟨y,⟨ne,he⟩,w,q,eq,e⟩

theorem below_of_near (e : ht x = N) (k : y ≠ x) (h : AtMost 1 N y x) : Below x y := by
  refine ⟨k,?_⟩
  rcases h.1 with h'|h'
  · exact h'
  · have l : ht y ≤ N := h.2.1 0
    exact (k (rank_eq (refines_of_parallel h') (l.trans e.ge)).symm).elim

theorem link_iff (e : ht x = N) :
    link (AtMost 1 N) x y z ↔
      Below x y ∧ Below x z ∧ (Refines y z ∨ Refines z y) := by
  constructor
  · rintro ⟨a,b,c,h,k⟩
    exact ⟨below_of_near e b h,below_of_near e c k,
      a.1.imp refines_of_parallel refines_of_parallel⟩
  rintro ⟨a,b,h⟩
  have bx : Bounded N x := fun i => by rw [Subsingleton.elim i 0]; exact e.le
  have by' : Bounded N y := fun i =>
    (height_strict.monotone (refines_of_parallel a.2 i)).trans (bx i)
  have bz : Bounded N z := fun i =>
    (height_strict.monotone (refines_of_parallel b.2 i)).trans (bx i)
  refine ⟨⟨?_,by',bz⟩,a.1,b.1,⟨.inl a.2,by',bx⟩,⟨.inl b.2,bz,bx⟩⟩
  rcases h with h|h
  · exact .inl (fun i => elementary_between (a.2 i) (h i) (refines_of_parallel b.2 i))
  · exact .inr (fun i => elementary_between (b.2 i) (h i) (refines_of_parallel a.2 i))

/-- The vertex maps reverse the inclusion order on nonempty matchings,
hence preserve the undirected flag relation. -/
theorem link_retraction (x : Point 1) (e : ht x = N) :
    ∃ (f : Point 1 → Finset ℕ) (g : Finset ℕ → Point 1),
      (∀ y z, link (AtMost 1 N) x y z → Matching (N-1) (f y) (f z)) ∧
      (∀ a b, Matching (N-1) a b → link (AtMost 1 N) x (g a) (g b)) ∧
      (∀ y, link (AtMost 1 N) x y y → g (f y) = y) := by
  classical
  have forward (y : Point 1) :
      ∃ a, Below x y → Good (N-1) a ∧ Represents x y a := by
    by_cases h : Below x y
    · obtain ⟨a,ha,k⟩ := below_marked h
      exact ⟨a,fun _ => ⟨by rw [←e];exact ha,k⟩⟩
    · exact ⟨∅,fun b => (h b).elim⟩
  have backward (a : Finset ℕ) :
      ∃ y, Good (N-1) a → Below x y ∧ Represents x y a := by
    by_cases h : Good (N-1) a
    · obtain ⟨y,hy,k⟩ := marked_below x (a:=a) (by rw [e];exact h)
      exact ⟨y,fun _ => ⟨hy,k⟩⟩
    · exact ⟨x,fun b => (h b).elim⟩
  choose f hf using forward
  choose g hg using backward
  refine ⟨f,g,?_,?_,?_⟩
  · intro y z h
    obtain ⟨p,q,k⟩ := (link_iff e).mp h
    obtain ⟨a,b⟩ := hf y p
    obtain ⟨c,d⟩ := hf z q
    exact ⟨a,c,k.symm.imp (represents_order d b).mp (represents_order b d).mp⟩
  · rintro a b ⟨ha,hb,h⟩
    obtain ⟨p,q⟩ := hg a ha
    obtain ⟨r,s⟩ := hg b hb
    exact (link_iff e).mpr
      ⟨p,r,h.symm.imp (represents_order q s).mpr (represents_order s q).mpr⟩
  · intro y h
    obtain ⟨p,q⟩ := hf y ((link_iff e).mp h).1
    exact represents_unique (hg _ p).2 q

/-- Every descending link at height N is as connected as the matching
complex of the path on N vertices. -/
theorem links_from_matchings
    (hf : ∀ {m n : ℕ}, 3*m+1 ≤ n → Fills m (univ : Set (Realization (Matching n))) univ) :
    ∀ m, ConnectedLinks m := by
  intro m N hN x e
  obtain ⟨f,g,p,q,r⟩ := link_retraction x e
  have hg : Good (N-1) {0} := by
    refine ⟨⟨0,Finset.mem_singleton_self _⟩,?_,?_⟩
    · intro i hi
      rw [Finset.mem_singleton.mp hi]
      omega
    · intro i hi
      rw [Finset.mem_singleton.mp hi]
      simp
  have hs : Matching (N-1) {0} {0} := ⟨hg,hg,.inl (Finset.Subset.refl _)⟩
  exact ⟨⟨vertex _ (q _ _ hs)⟩,fills_retract f g p q r (hf (by omega))⟩

end
end Schesler.DyadicAction.Forest.Stein
