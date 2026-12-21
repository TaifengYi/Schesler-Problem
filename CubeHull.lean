/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeAlgebra

@[expose] public section


open Finset
namespace Schesler.Wall
noncomputable section
open scoped Classical
variable {H V : Type} [Group H] (L : GraphAction H V)
    {x : RAAG L} {s t : Finset (V × Bool)} {m : ℕ} {D : Finset (RAAG L)}

private theorem coord_eq_iff (a : V × Bool) (hs : Compatible L s) :
    coord L a (x * word L s) = coord L a x ↔ a ∉ s ∧ rev a ∉ s := by
  rw [coord_mul,coord_word L _ hs]
  split_ifs <;> simp_all

/-- A subcube missing the origin shares a constant coordinate with the
opposite vertex. We find such a coordinate using the origin of the subcube. -/
private theorem separating_coordinate (hs : Compatible L s) (hd : IsBox L m D)
    (hsub : D ⊆ box L x s) (hx : x ∉ D) :
    ∃ a, coord L a x ≠ coord L a (x * word L s) ∧
      ∀ z ∈ D, coord L a z = coord L a (x * word L s) := by
  obtain ⟨z,u,hu,_,rfl⟩ := hd
  have hz := hsub (mem_box L z u)
  obtain ⟨t,ht,_,e⟩ := box_rebase L hs hz
  have hut := (box_subset_iff L (x:=z) hu ht).mp (by rwa [← e])
  obtain ⟨v,hv,ev⟩ := (mem_box_iff L).mp (e ▸ mem_box L x s)
  have hn : ¬ v ⊆ u := fun h => hx ((mem_box_iff L).mpr ⟨_,h,ev⟩)
  obtain ⟨a,av,au⟩ := Finset.not_subset.mp hn
  have ex : coord L a x = coord L a z + 1 := by
    rw [← ev,coord_mul,coord_present L (ht.subset hv) av]
  obtain ⟨r,hr,er⟩ := (mem_box_iff L).mp hz
  have ar : rev a ∈ r := by
    have ee := congrArg (coord L a) er
    rw [coord_mul,coord_word L _ (hs.subset hr)] at ee
    split_ifs at ee <;> first | assumption | omega
  have aS : a ∉ s := fun h => rev_ne a (hs.fst_inj (hr ar) h rfl)
  have ey : coord L a (x * word L s) = coord L a z := by
    rw [coord_mul,coord_word L _ hs,ite_eq_right aS,ite_eq_left (hr ar)]
    omega
  have anu : rev a ∉ u := fun h => rev_ne a (ht.fst_inj (hut h) (hv av) rfl)
  refine ⟨a,by omega,fun w hw => ?_⟩
  obtain ⟨p,hp,rfl⟩ := (mem_box_iff L).mp hw
  exact ((coord_eq_iff L _ (hu.subset hp)).mpr
    ⟨fun h => au (hp h),fun h => anu (hp h)⟩).trans ey.symm

/-- The least face containing a given face and the opposite vertex
still misses the origin. This choice is monotone under inclusion. -/
theorem exists_hull (hs : Compatible L s) (hm : s.card ≤ m) (hd : IsBox L m D)
    (hsub : D ⊆ box L x s) (hx : x ∉ D) :
    ∃ E, IsBox L m E ∧ D ⊆ E ∧ E ⊆ box L x s ∧ x ∉ E ∧ x * word L s ∈ E ∧
      ∀ W, IsBox L m W → W ⊆ box L x s → D ⊆ W → x * word L s ∈ W → E ⊆ W := by
  let y := x * word L s
  obtain ⟨a,ex,ed⟩ := separating_coordinate L hs hd hsub hx
  obtain ⟨t,ht,ct,et⟩ := box_rebase L hs (end_mem_box L x s)
  let B := t.filter (fun b => ∃ u ⊆ t, b ∈ u ∧ y * word L u ∈ D)
  have sub : B ⊆ t := filter_subset _ _
  have cb : B.card ≤ m := (card_le_card sub).trans (ct.le.trans hm)
  refine ⟨box L y B,⟨y,B,ht.subset sub,cb,rfl⟩,?_,?_,?_,mem_box L y B,?_⟩
  · intro z hz
    obtain ⟨u,hu,eu⟩ := (mem_box_iff L).mp (et ▸ hsub hz)
    exact (mem_box_iff L).mpr ⟨u,fun b hb => mem_filter.mpr
      ⟨hu hb,u,hu,hb,eu.symm ▸ hz⟩,eu⟩
  · rw [et]
    exact box_mono L y sub
  · have absent (b) (hb : b ∈ B) : b ≠ a ∧ b ≠ rev a := by
      obtain ⟨_,u,hu,bu,ud⟩ := mem_filter.mp hb
      have he := (coord_eq_iff L (x:=y) a (ht.subset hu)).mp (ed _ ud)
      exact ⟨fun e => he.1 (e ▸ bu),fun e => he.2 (e ▸ bu)⟩
    intro h
    obtain ⟨p,hp,ep⟩ := (mem_box_iff L).mp h
    apply ex
    change coord L a x = coord L a y
    rw [← ep]
    exact (coord_eq_iff L a (ht.subset (hp.trans sub))).mpr
      ⟨fun h => (absent _ (hp h)).1 rfl,fun h => (absent _ (hp h)).2 rfl⟩
  · rintro _ ⟨z,w,hw,_,rfl⟩ _ dW yW
    obtain ⟨p,hp,_,ep⟩ := box_rebase L hw yW
    rw [ep] at dW ⊢
    apply box_mono L
    intro b hb
    obtain ⟨_,u,hu,bu,ud⟩ := mem_filter.mp hb
    obtain ⟨v,hv,ev⟩ := (mem_box_iff L).mp (dW ud)
    have eq := word_inj L (hp.subset hv) (ht.subset hu) (mul_left_cancel ev)
    exact hv (eq.symm ▸ bu)

end
end Schesler.Wall
