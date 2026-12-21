/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownForest
public import BrownMatchingBase

@[expose] public section


namespace Schesler.DyadicAction.Forest.Stein

/-- Indices of the first leaves in simultaneous adjacent pairs. -/
def marks : Word → Finset ℕ
  | [] => ∅
  | false :: w => (marks w).image (fun n => n+1)
  | true :: w => insert 0 ((marks w).image (fun n => n+2))

theorem marks_nil : marks [] = ∅ := rfl

theorem marks_true (w : Word) : 0 ∈ marks (true :: w) := by simp [marks]

theorem marks_false (w : Word) : 0 ∉ marks (false :: w) := by simp [marks]

theorem marks_succ (w : Word) (n : ℕ) : n+1 ∈ marks (false :: w) ↔ n ∈ marks w := by
  simp [marks]

theorem marks_two (w : Word) (n : ℕ) : n+2 ∈ marks (true :: w) ↔ n ∈ marks w := by
  simp [marks]

theorem marks_one (w : Word) : 1 ∉ marks (true :: w) := by simp [marks]

theorem marks_bounds (w : Word) : ∀ i ∈ marks w, i+1 < width w ∧ i+1 ∉ marks w := by
  induction w with
  | nil => simp [marks]
  | cons b w ih =>
    cases b
    · rintro (_|i) h
      · exact (marks_false w h).elim
      obtain ⟨lt,no⟩ := ih i ((marks_succ _ _).mp h)
      exact ⟨Nat.succ_lt_succ lt,fun k => no ((marks_succ _ _).mp k)⟩
    · rintro (_|_|i) h
      · exact ⟨by simp [width],marks_one w⟩
      · exact (marks_one w h).elim
      obtain ⟨lt,no⟩ := ih i ((marks_two _ _).mp h)
      exact ⟨Nat.succ_lt_succ (Nat.succ_lt_succ lt),fun k => no ((marks_two _ _).mp k)⟩

theorem marks_good {w : Word} (h : (marks w).Nonempty) : Good (width w - 1) (marks w) :=
  ⟨h,fun i hi => by have := (marks_bounds w i hi).1; omega,fun i hi => (marks_bounds w i hi).2⟩

private noncomputable def shiftDown (s : Finset ℕ) (d : ℕ) :=
  s.preimage (fun i => i+d) ((show Function.Injective (fun i : ℕ => i+d)
    from fun _ _ e => Nat.add_right_cancel e).injOn)

private theorem shift_iff (s : Finset ℕ) (d i : ℕ) : i ∈ shiftDown s d ↔ i+d ∈ s :=
  Finset.mem_preimage

theorem marks_build (n : ℕ) {s : Finset ℕ} (h : ∀ i ∈ s, i+1 < n ∧ i+1 ∉ s) :
    ∃ w, width w = n ∧ marks w = s := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have step (d : ℕ) (hd : 0 < d) (le : d ≤ n) :
        ∃ w, width w = n-d ∧ marks w = shiftDown s d := by
      apply ih (n-d) (by omega)
      intro i hi
      obtain ⟨hl,hno⟩ := h _ ((shift_iff _ _ _).mp hi)
      exact ⟨by omega,fun e => hno (by
        rw [show i+d+1 = i+1+d by omega]
        exact (shift_iff _ _ _).mp e)⟩
    by_cases hz : 0 ∈ s
    · obtain ⟨le,no⟩ := h 0 hz
      obtain ⟨w,hw,eq⟩ := step 2 (by decide) le
      refine ⟨true :: w,by rw [width,hw,Nat.sub_add_cancel le],?_⟩
      apply Finset.ext
      rintro (_|_|i)
      · exact iff_of_true (marks_true w) hz
      · exact iff_of_false (marks_one w) no
      · rw [marks_two,eq,shift_iff]
    · by_cases hn : n = 0
      · refine ⟨[],hn.symm,Finset.ext (fun i => iff_of_false (by simp [marks]) ?_)⟩
        intro hi
        have := (h i hi).1
        omega
      obtain ⟨w,hw,eq⟩ := step 1 (by decide) (Nat.pos_of_ne_zero hn)
      refine ⟨false :: w,by rw [width,hw,Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)],?_⟩
      apply Finset.ext
      rintro (_|i)
      · exact iff_of_false (marks_false w) hz
      · rw [marks_succ,eq,shift_iff]

theorem marks_surj {n : ℕ} {s : Finset ℕ} (h : Good n s) :
    ∃ w, width w = n+1 ∧ marks w = s :=
  marks_build _ (fun i hi => ⟨Nat.succ_lt_succ (h.2.1 i hi),h.2.2 i hi⟩)

end Schesler.DyadicAction.Forest.Stein
