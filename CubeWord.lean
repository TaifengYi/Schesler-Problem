/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeBase

@[expose] public section


open Finset
namespace Schesler.Wall
noncomputable section
open scoped Classical
variable {H V : Type} [Group H] (L : GraphAction H V)
    {s t : Finset (V × Bool)} {a b : V × Bool}

theorem Compatible.subset {L : GraphAction H V} (h : Compatible L s) (e : t ⊆ s) :
    Compatible L t := fun x hx y hy => h x (e hx) y (e hy)

theorem Compatible.fst_inj {L : GraphAction H V} (h : Compatible L s)
    (ha : a ∈ s) (hb : b ∈ s) (e : a.1 = b.1) : a = b := by
  by_contra ne
  have he := h a ha b hb ne
  rw [e] at he
  exact L.irr _ he

@[simp] theorem word_empty : word L ∅ = 1 := by simp [word]
@[simp] theorem word_singleton (a : V × Bool) : word L {a} = step L a := by simp [word]

theorem word_insert (h : Compatible L (insert a s)) (ha : a ∉ s) :
    word L (insert a s) = step L a * word L s := by
  apply ((Finset.toList_insert ha).map (step L)).prod_eq'
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj _
  have hi' := mem_toList.mp (List.getElem_mem hi)
  have hj' := mem_toList.mp (List.getElem_mem hj)
  by_cases e : (insert a s : Finset _).toList[i] = (insert a s : Finset _).toList[j]
  · rw [e]
  exact commute L (h _ hi' _ hj' e)

theorem mem_box_iff {x y : RAAG L} :
    y ∈ box L x s ↔ ∃ u ⊆ s, x * word L u = y := by
  simp only [box,mem_image,mem_powerset]

theorem mem_box (x : RAAG L) (s : Finset (V × Bool)) : x ∈ box L x s :=
  (mem_box_iff L).mpr ⟨∅,empty_subset _,by rw [word_empty,mul_one]⟩

theorem end_mem_box (x : RAAG L) (s : Finset (V × Bool)) :
    x * word L s ∈ box L x s := (mem_box_iff L).mpr ⟨s,Subset.refl _,rfl⟩

@[simp] theorem box_empty (x : RAAG L) : box L x ∅ = {x} := by
  ext y
  simp [mem_box_iff,eq_comm]

theorem isBox_singleton (m : ℕ) (x : RAAG L) : IsBox L m {x} :=
  ⟨x,∅,by simp [Compatible],by simp,(box_empty L x).symm⟩

theorem box_mono (x : RAAG L) (h : s ⊆ t) : box L x s ⊆ box L x t :=
  image_subset_image (powerset_mono.mpr h)

/-- Abelian exponent in one generator, counted in the chosen orientation. -/
def exponent (a : V × Bool) : RAAG L →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f:=fun v => Multiplicative.ofAdd
    (if v = a.1 then (if a.2 then (1:ℤ) else -1) else 0)) (by
    rintro _ ⟨u,v,_,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    rw [mul_comm (Multiplicative.ofAdd _) _,mul_inv_cancel_right,mul_inv_cancel])

def coord (a : V × Bool) (x : RAAG L) := (exponent L a x).toAdd

theorem coord_mul (a : V × Bool) (x y : RAAG L) :
    coord L a (x*y) = coord L a x + coord L a y := by rw [coord,map_mul];rfl

theorem coord_letter (a : V × Bool) (v : V) :
    coord L a (letter L v) = (if v = a.1 then (if a.2 then (1:ℤ) else -1) else 0) :=
  congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of _)

theorem coord_step (a b : V × Bool) :
    coord L a (step L b) = if a = b then 1 else if a = rev b then -1 else 0 := by
  have inv (x : RAAG L) : coord L a x⁻¹ = -coord L a x := by rw [coord,map_inv];rfl
  rcases a with ⟨u,_|_⟩ <;> rcases b with ⟨v,_|_⟩ <;>
    simp [step,rev,inv,coord_letter,eq_comm (a:=u) (b:=v)] <;> split <;> norm_num

private theorem coord_zero (hs : Compatible L s) (ha : a ∉ s) (hr : rev a ∉ s) :
    coord L a (word L s) = 0 := by
  induction s using Finset.induction_on with
  | empty => rw [word_empty,coord,map_one];rfl
  | @insert b s hb ih =>
    have h : a ≠ b := fun e => ha (mem_insert.mpr (Or.inl e))
    have h' : a ≠ rev b := fun e => hr
      (mem_insert.mpr (Or.inl (by rw [e,rev_rev])))
    rw [word_insert L hs hb,coord_mul,coord_step,ite_eq_right h,ite_eq_right h',zero_add]
    exact ih (hs.subset (subset_insert _ _))
      (fun he => ha (mem_insert_of_mem he)) (fun he => hr (mem_insert_of_mem he))

theorem coord_present (hs : Compatible L s) (ha : a ∈ s) :
    coord L a (word L s) = 1 := by
  have h' : rev a ∉ s := fun he => rev_ne _ (hs.fst_inj he ha rfl)
  have e : word L s = step L a * word L (s.erase a) :=
    (congrArg _ (insert_erase ha)).symm.trans
      (word_insert L ((insert_erase ha).symm ▸ hs) (notMem_erase _ _))
  rw [e,coord_mul,coord_step,ite_eq_left rfl,coord_zero L
    (hs.subset (erase_subset _ _)) (notMem_erase _ _)
    (fun he => h' (erase_subset _ _ he)),add_zero]

theorem coord_word (a : V × Bool) (hs : Compatible L s) :
    coord L a (word L s) = if a ∈ s then 1 else if rev a ∈ s then -1 else 0 := by
  by_cases ha : a ∈ s
  · rw [ite_eq_left ha,coord_present L hs ha]
  rw [ite_eq_right ha]
  by_cases hr : rev a ∈ s
  · have e : word L s = step L (rev a) * word L (s.erase (rev a)) :=
      (congrArg _ (insert_erase hr)).symm.trans
        (word_insert L ((insert_erase hr).symm ▸ hs) (notMem_erase _ _))
    rw [ite_eq_left hr,e,coord_mul,coord_step,ite_eq_right (rev_ne a).symm,rev_rev,
      ite_eq_left rfl,coord_zero L (hs.subset (erase_subset _ _))
        (fun he => ha (erase_subset _ _ he)) (notMem_erase _ _),add_zero]
  rw [ite_eq_right hr,coord_zero L hs ha hr]

theorem word_inj (hs : Compatible L s) (ht : Compatible L t)
    (he : word L s = word L t) : s = t := by
  ext a
  have h := congrArg (coord L a) he
  rw [coord_word L a hs,coord_word L a ht] at h
  split_ifs at h <;> simp_all

theorem end_ne (x : RAAG L) (hs : Compatible L s) (hn : s.Nonempty) :
    x * word L s ≠ x := fun he => hn.ne_empty
      (word_inj L hs (by simp [Compatible]) (mul_left_cancel (a:=x)
        (he.trans (by rw [word_empty,mul_one]))))

end
end Schesler.Wall
