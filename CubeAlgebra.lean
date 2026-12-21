/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeWord

@[expose] public section


open Finset
namespace Schesler.Wall
noncomputable section
open scoped Classical
variable {H V : Type} [Group H] (L : GraphAction H V)
    {x : RAAG L} {s t : Finset (V × Bool)} {a : V × Bool}

theorem box_subset_iff (hs : Compatible L s) (ht : Compatible L t) :
    box L x s ⊆ box L x t ↔ s ⊆ t := by
  refine ⟨fun h => ?_,box_mono L x⟩
  obtain ⟨u,hu,e⟩ := (mem_box_iff L).mp (h (end_mem_box L x s))
  exact (word_inj L hs (ht.subset hu) (mul_left_cancel e.symm)).symm ▸ hu

theorem box_insert (x : RAAG L) (h : Compatible L (insert a s)) (ha : a ∉ s) :
    box L x (insert a s) = box L x s ∪ box L (x * step L a) s := by
  have he (u) (hu : u ⊆ s) :
      x * word L (insert a u) = x * step L a * word L u := by
    rw [word_insert L (h.subset (insert_subset_insert a hu)) (fun h' => ha (hu h')),mul_assoc]
  ext y
  rw [mem_union]
  constructor
  · intro hy
    obtain ⟨u,hu,rfl⟩ := (mem_box_iff L).mp hy
    by_cases ha' : a ∈ u
    · have sub : u.erase a ⊆ s := fun b hb => (mem_insert.mp
        (hu (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
      right
      exact (mem_box_iff L).mpr ⟨u.erase a,sub,(he _ sub).symm.trans
        (by rw [insert_erase ha'])⟩
    left
    exact (mem_box_iff L).mpr ⟨u,fun b hb =>
      (mem_insert.mp (hu hb)).resolve_left (fun e => ha' (e ▸ hb)),rfl⟩
  · rintro (hy|hy)
    · exact box_mono L x (subset_insert _ _) hy
    obtain ⟨u,hu,rfl⟩ := (mem_box_iff L).mp hy
    exact (mem_box_iff L).mpr ⟨insert a u,insert_subset_insert a hu,he u hu⟩

private theorem flip_base (x : RAAG L) (hs : Compatible L s) (ha : a ∈ s) :
    Compatible L (insert (rev a) (s.erase a)) ∧
    (insert (rev a) (s.erase a)).card = s.card ∧
    box L x s = box L (x * step L a) (insert (rev a) (s.erase a)) := by
  have hne : rev a ∉ s.erase a := fun h => rev_ne a
    (hs.fst_inj (mem_erase.mp h).2 ha rfl)
  have hc : Compatible L (insert (rev a) (s.erase a)) := by
    intro b hb c hc ne
    rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hc with rfl|hc
    · exact (ne rfl).elim
    · exact hs a ha _ (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm
    · exact hs _ (mem_erase.mp hb).2 a ha (mem_erase.mp hb).1
    · exact hs _ (mem_erase.mp hb).2 _ (mem_erase.mp hc).2 ne
  refine ⟨hc,by rw [card_insert_of_notMem hne,card_erase_add_one ha],?_⟩
  have h := box_insert L x (a:=a) (s:=s.erase a) (by rwa [insert_erase ha]) (notMem_erase _ _)
  rw [insert_erase ha] at h
  rw [h,box_insert L _ hc hne,step_rev,mul_inv_cancel_right,union_comm]

private theorem rebase_word {u : Finset (V × Bool)} (h : Compatible L s) (hu : u ⊆ s) :
    ∃ t, Compatible L t ∧ t.card = s.card ∧ box L x s = box L (x * word L u) t := by
  induction u using Finset.induction_on generalizing x s with
  | empty => exact ⟨s,h,rfl,by rw [word_empty,mul_one]⟩
  | @insert a u ha ih =>
    obtain ⟨aS,uS⟩ := insert_subset_iff.mp hu
    obtain ⟨hc,ec,eb⟩ := flip_base L x h aS
    have sub : u ⊆ insert (rev a) (s.erase a) := fun b hb =>
      mem_insert_of_mem (mem_erase.mpr ⟨fun e => ha (e ▸ hb),uS hb⟩)
    obtain ⟨t,ht,ct,et⟩ := ih (x:=x * step L a) hc sub
    exact ⟨t,ht,ct.trans ec,by rw [word_insert L (h.subset hu) ha,← mul_assoc,eb,et]⟩

/-- Every vertex of a cube can serve as its origin. -/
theorem box_rebase {y : RAAG L} (h : Compatible L s) (hy : y ∈ box L x s) :
    ∃ t, Compatible L t ∧ t.card = s.card ∧ box L x s = box L y t := by
  obtain ⟨u,hu,rfl⟩ := (mem_box_iff L).mp hy
  exact rebase_word L h hu

end
end Schesler.Wall
