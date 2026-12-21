/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution

@[expose] public section


namespace Schesler.Wall
noncomputable section

variable {H V : Type} [Group H] (L : GraphAction H V) {x : RAAG L} {a b : V × Bool}

def step (a : V × Bool) := if a.2 then letter L a.1 else (letter L a.1)⁻¹

def rev (a : V × Bool) : V × Bool := (a.1,!a.2)

@[simp] theorem rev_rev (a : V × Bool) : rev (rev a) = a := by simp [rev]
@[simp] theorem rev_fst (a : V × Bool) : (rev a).1 = a.1 := rfl
@[simp] theorem rev_ne (a : V × Bool) : rev a ≠ a := by
  rcases a with ⟨x,_|_⟩ <;> simp [rev]
@[simp] theorem step_rev (a : V × Bool) : step L (rev a) = (step L a)⁻¹ := by
  rcases a with ⟨x,_|_⟩ <;> simp [rev,step]

theorem commute (he : L.edge a.1 b.1) : Commute (step L a) (step L b) := by
  have h : Commute (letter L a.1) (letter L b.1) :=
    mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (commute_letter L he))
  unfold step
  split <;> split
  · exact h
  · exact h.inv_right
  · exact h.inv_left
  · exact h.inv_left.inv_right

/-- A word in the signed vertex generators. -/
inductive Path : RAAG L → ℕ → Prop
  | one : Path 1 0
  | snoc {x : RAAG L} {n : ℕ} (p : Path x n) (a : V × Bool) : Path (x * step L a) (n+1)

theorem Path.append {n m : ℕ} {y : RAAG L} (p : Path L x n) (q : Path L y m) :
    Path L (x * y) (n+m) := by
  induction q with
  | one => simpa using p
  | snoc _ a ih => rw [← mul_assoc]; exact ih.snoc a

theorem exists_path (x : RAAG L) : ∃ n, Path L x n := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective (relations L) x
  induction w with
  | one => rw [map_one]; exact ⟨0,.one⟩
  | of a =>
    exact ⟨1,by change Path L (step L (a,true)) 1; rw [← one_mul (step L (a,true))]; exact .snoc .one _⟩
  | inv_of a _ =>
    rw [map_inv]
    exact ⟨1,by change Path L (step L (a,false)) 1; rw [← one_mul (step L (a,false))]; exact .snoc .one _⟩
  | mul x y hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    rw [map_mul]
    exact ⟨_,Path.append L hn hm⟩

open scoped Classical in
def length (x : RAAG L) := Nat.find (exists_path L x)

theorem minimal (x : RAAG L) : Path L x (length L x) := by
  classical
  exact Nat.find_spec (exists_path L x)

theorem length_le {n : ℕ} (h : Path L x n) : length L x ≤ n := by
  classical
  exact Nat.find_min' (exists_path L x) h

@[simp] theorem length_one : length L 1 = 0 := Nat.eq_zero_of_le_zero (length_le L .one)

def Down (x : RAAG L) (a : V × Bool) := length L (x * step L a) < length L x

end
end Schesler.Wall
