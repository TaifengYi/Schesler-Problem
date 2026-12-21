/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import DescendingBox

@[expose] public section


open Finset
namespace Schesler.Wall
noncomputable section
open scoped Classical

variable {H V : Type} [Group H] (L : GraphAction H V)
    {A : Finset (RAAG L)} {x : RAAG L} {s : Finset (V × Bool)}

/-- Finite vertex sets closed under downward steps. -/
def Ideal (A : Finset (RAAG L)) : Prop :=
  1 ∈ A ∧ ∀ x ∈ A, ∀ a, Down L x a → x * step L a ∈ A

private theorem ideal_one : Ideal L {1} := by
  refine ⟨mem_singleton_self _,?_⟩
  intro x hx a ha
  rw [mem_singleton.mp hx,Down,length_one] at ha
  omega

private theorem ideal_union {B : Finset (RAAG L)} (h : Ideal L A) (k : Ideal L B) :
    Ideal L (A ∪ B) := by
  refine ⟨mem_union_left _ h.1,fun x hx a ha => ?_⟩
  exact mem_union.mpr ((mem_union.mp hx).imp
    (fun y => h.2 x y a ha) (fun y => k.2 x y a ha))

private theorem ideal_vertex (x : RAAG L) : ∃ A, Ideal L A ∧ x ∈ A := by
  induction x using WellFounded.induction (measure (length L)).wf with
  | h x ih =>
    let D := (finite_down L x).toFinset
    have hD (a : V × Bool) : a ∈ D ↔ Down L x a := Set.Finite.mem_toFinset _
    have get (a : V × Bool) : ∃ B, Ideal L B ∧ (a ∈ D → x * step L a ∈ B) := by
      by_cases ha : a ∈ D
      · obtain ⟨B,hB,mB⟩ := ih (x * step L a) ((hD _).mp ha)
        exact ⟨B,hB,fun _ => mB⟩
      exact ⟨_,ideal_one L,fun h => (ha h).elim⟩
    choose B hB mB using get
    refine ⟨insert x (insert 1 (D.biUnion B)),⟨by simp,?_⟩,mem_insert_self _ _⟩
    intro y hy b hb
    rcases mem_insert.mp hy with rfl|h
    · have hd := (hD b).mpr hb
      exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨b,hd,mB b hd⟩))
    rcases mem_insert.mp h with h|h
    · rw [h,Down,length_one] at hb; omega
    obtain ⟨a,ha,hy⟩ := mem_biUnion.mp h
    exact mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,(hB a).2 y hy b hb⟩))

theorem ideal_exists (S : Finset (RAAG L)) : ∃ A, Ideal L A ∧ S ⊆ A := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,ideal_one L,empty_subset _⟩
  | @insert x S _ ih =>
    obtain ⟨A,hA,sA⟩ := ih
    obtain ⟨B,hB,mB⟩ := ideal_vertex L x
    exact ⟨_,ideal_union L hA hB,insert_subset_iff.mpr
      ⟨mem_union_right _ mB,sA.trans subset_union_left⟩⟩

private theorem ideal_end (h : Ideal L A) (hx : x ∈ A) (hd : ∀ a ∈ s, Down L x a) :
    x * word L s ∈ A := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa
  | @insert a s ha ih =>
    have hs := down_compatible L hd
    rw [word_insert L hs ha,← mul_assoc]
    refine ih (h.2 x hx a (hd _ (mem_insert_self _ _))) ?_
    intro b hb
    exact (down_iff L (a:=b) (b:=a) (hs b (mem_insert_of_mem hb) a (mem_insert_self _ _)
      (fun e => ha (e ▸ hb)))).mpr (hd b (mem_insert_of_mem hb))

theorem Ideal.box (h : Ideal L A) (hx : x ∈ A) (hd : ∀ a ∈ s, Down L x a) :
    box L x s ⊆ A := by
  intro y hy
  obtain ⟨u,hu,rfl⟩ := (mem_box_iff L).mp hy
  exact ideal_end L h hx (fun a ha => hd a (hu ha))

theorem Ideal.erase (h : Ideal L A) (hx : x ≠ 1) (hm : ∀ y ∈ A, length L y ≤ length L x) :
    Ideal L (A.erase x) := by
  refine ⟨mem_erase.mpr ⟨hx.symm,h.1⟩,?_⟩
  intro y hy a ha
  have hy' := (mem_erase.mp hy).2
  have l : length L (y * step L a) < length L x := lt_of_lt_of_le ha (hm y hy')
  exact mem_erase.mpr ⟨ne_of_apply_ne (length L) l.ne,h.2 y hy' a ha⟩

end
end Schesler.Wall
