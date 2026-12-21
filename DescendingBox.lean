/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import WallLength
public import CubeWord

@[expose] public section


open Finset
namespace Schesler.Wall
noncomputable section
open scoped Classical

variable {H V : Type} [Group H] (L : GraphAction H V)
    {x y : RAAG L} {s t : Finset (V × Bool)}

theorem down_compatible (h : ∀ a ∈ s, Down L x a) : Compatible L s :=
  fun a ha b hb e => down_edge L (h a ha) (h b hb) e

theorem length_word_down (h : ∀ a ∈ s, Down L x a) :
    length L (x * word L s) + s.card = length L x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert a s ha ih =>
    have hs := down_compatible L h
    rw [word_insert L hs ha,← mul_assoc,card_insert_of_notMem ha]
    have he (b) (hb : b ∈ s) : Down L (x * step L a) b :=
      (down_iff L (a:=b) (b:=a) (hs b (mem_insert_of_mem hb) a (mem_insert_self _ _)
        (fun e => ha (e ▸ hb)))).mpr (h b (mem_insert_of_mem hb))
    have hn := ih he
    have hl := h a (mem_insert_self _ _)
    unfold Down at hl
    rcases length_step L x a with e|e <;> omega

theorem box_down_lt (h : ∀ a ∈ s, Down L x a) (hy : y ∈ box L x s) (hne : y ≠ x) :
    length L y < length L x := by
  obtain ⟨u,e,rfl⟩ := (mem_box_iff L).mp hy
  have hn : u.Nonempty := ne_empty_iff_nonempty.mp (by rintro rfl; simp at hne)
  have hc := length_word_down L (s:=u) (fun a ha => h a (e ha))
  have hp := card_pos.mpr hn
  omega

theorem down_of_max (h : ∀ y ∈ box L x s, length L y ≤ length L x) :
    ∀ a ∈ s, Down L x a := by
  intro a ha
  have hs : x * step L a ∈ box L x s :=
    (mem_box_iff L).mpr ⟨{a},singleton_subset_iff.mpr ha,by rw [word_singleton]⟩
  have hl := h _ hs
  unfold Down
  rcases length_step L x a with e|e <;> omega

end
end Schesler.Wall
