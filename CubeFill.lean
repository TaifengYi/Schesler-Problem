/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeIdeal
public import FaceLink
public import CubeSingleton

@[expose] public section


open Finset
namespace Schesler.Wall
noncomputable section
open FlagSpace
open scoped Classical
variable {H V : Type} [Group H] (L : GraphAction H V) [LinearOrder (Finset (RAAG L))]
  {A : Finset (RAAG L)} {x : RAAG L} {m : ℕ}

omit [LinearOrder (Finset (RAAG L))] in
theorem cube_nonempty (m : ℕ) : Nonempty (Realization (Faces L m)) :=
  ⟨vertex {1} ⟨isBox_singleton L _ _,isBox_singleton L _ _,.inl (Subset.refl _)⟩⟩

private def part (A : Finset (RAAG L)) (x : RAAG L)
    (T : Finset (Finset (RAAG L))) (C : Finset (RAAG L)) := C ⊆ A.erase x ∨ C ∈ T

/-- Delete the cubes incident to a longest vertex in increasing order of size.
At its singleton the link is a simplex skeleton. At each remaining cube
the lower faces away from the vertex give a contractible part of the link. -/
private theorem part_fills (ha : Ideal L A) (hx : x ∈ A) (hn : x ≠ 1)
    (hm : ∀ y ∈ A, length L y ≤ length L x)
    (base : Fills (m+1) (Set.univ : Set (Realization
      (Allowed L (m+1) (fun C => C ⊆ A.erase x)))) Set.univ)
    (T : Finset (Finset (RAAG L)))
    (ht : ∀ C ∈ T, IsBox L (m+1) C ∧ x ∈ C ∧ C ⊆ A)
    (hall : {x} ∈ T → ∀ C, IsBox L (m+1) C → x ∈ C → C ⊆ A → C ∈ T) :
    Fills (m+1) (Set.univ : Set (Realization (Allowed L (m+1) (part L A x T)))) Set.univ := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|nt
    · subst T
      rw [show part L A x ∅ = (fun C => C ⊆ A.erase x) from funext (fun C => by simp [part])]
      exact base
    obtain ⟨C,hc,minc⟩ := T.exists_min_image Finset.card nt
    obtain ⟨bc,xc,sc⟩ := ht _ hc
    have pc : part L A x T C := .inr hc
    have no (D) (hd : D ⊂ C) : D ∉ T :=
      fun h => (not_lt_of_ge (minc D h)) (card_lt_card hd)
    have smaller := ih (T.erase C) (erase_ssubset hc)
      (fun D h => ht _ (mem_erase.mp h).2) (by
        intro h
        obtain ⟨ne,h⟩ := mem_erase.mp h
        exact (no {x} (show ({x} : Finset _) ⊂ C from ⟨singleton_subset_iff.mpr xc,fun sub => ne (Subset.antisymm (singleton_subset_iff.mpr xc) sub)⟩) h).elim)
    let P := part L A x T
    have link_ok :
        Nonempty (Realization (link (Allowed L (m+1) P) C)) ∧
        Fills m (Set.univ : Set (Realization (link (Allowed L (m+1) P) C))) Set.univ := by
      by_cases ec : C = {x}
      · subst C
        refine singleton_link L (m:=m+1) (D:={a | Down L x a}) (by omega)
          (exists_down L hn) (fun _ a _ b => down_edge L a b) ?_
        intro D
        constructor
        · rintro ⟨bD,pD,xD⟩
          have sD : D ⊆ A := pD.elim (fun s => s.trans (erase_subset _ _)) (fun h => (ht _ h).2.2)
          obtain ⟨y,s,cs,ms,rfl⟩ := bD
          obtain ⟨t,_,eq,et⟩ := box_rebase L cs xD
          refine ⟨t,?_,eq.le.trans ms,et⟩
          intro a ha'
          exact down_of_max L (s:=t) (fun z hz => hm z (sD (et.symm ▸ hz))) a ha'
        · rintro ⟨s,ds,ms,rfl⟩
          have hd : ∀ a ∈ s, Down L x a := fun _ h => ds h
          have bD : IsBox L (m+1) (box L x s) := ⟨x,s,down_compatible L hd,ms,rfl⟩
          exact ⟨bD,.inr (hall hc _ bD (mem_box L x s) (Ideal.box L ha hx hd)),mem_box L x s⟩
      · refine face_link L bc pc xc ec ?_
        intro D hd
        exact ⟨fun h he => notMem_erase _ _ ((h.resolve_right (no _ hd)) he),
          fun he => .inl (subset_erase.mpr ⟨hd.1.trans sc,he⟩)⟩
    apply add_vertex C (allowed_symm L _ _) link_ok.1 link_ok.2
    intro k hk f cf hf
    refine Simplex.enlarge cf ?_ ?_ smaller (Nat.lt_succ_of_le hk)
    · intro t u hu v hv
      have h := pair_of_mem _ hu hv
      exact ⟨h.1,h.2.1.imp_right (fun e => mem_erase.mpr ⟨fun he => hf t (he ▸ hu),e⟩),
        h.2.2.imp_right (fun e => mem_erase.mpr ⟨fun he => hf t (he ▸ hv),e⟩)⟩
    · intro u v h
      exact ⟨h.1,h.2.1.imp_right (fun a => (mem_erase.mp a).2),
        h.2.2.imp_right (fun a => (mem_erase.mp a).2)⟩

private theorem ideal_fills (m : ℕ) (A : Finset (RAAG L)) (ha : Ideal L A) :
    Fills (m+1) (Set.univ : Set (Realization (Allowed L (m+1) (fun C => C ⊆ A)))) Set.univ := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨x,hx,hm⟩ := A.exists_max_image (length L) ⟨1,ha.1⟩
    by_cases hn : x = 1
    · subst x
      have sub : A ⊆ {1} := by
        intro y hy
        by_contra he
        obtain ⟨a,hd⟩ := exists_down L (fun e => he (mem_singleton.mpr e))
        have h := hm y hy
        rw [length_one] at h
        unfold Down at hd
        omega
      have ok : Allowed L (m+1) (fun C => C ⊆ A) {1} {1} :=
        ⟨⟨isBox_singleton L _ _,isBox_singleton L _ _,.inl (Subset.refl _)⟩,
          singleton_subset_iff.mpr ha.1,singleton_subset_iff.mpr ha.1⟩
      refine Simplex.cone _ _ ok (fun D h => ?_)
      exact ⟨⟨⟨h.1.1,ok.1.1,.inl (h.2.1.trans sub)⟩,h.2.1,ok.2.1⟩,
        ⟨⟨ok.1.1,h.1.1,.inr (h.2.1.trans sub)⟩,ok.2.1,h.2.1⟩⟩
    have base := ih _ (erase_ssubset hx) (Ideal.erase L ha hn hm)
    let T := A.powerset.filter (fun C => IsBox L (m+1) C ∧ x ∈ C)
    have ht (C) (h : C ∈ T) : IsBox L (m+1) C ∧ x ∈ C ∧ C ⊆ A := by
      obtain ⟨s,b,e⟩ := mem_filter.mp h
      exact ⟨b,e,mem_powerset.mp s⟩
    have hall (C) (b : IsBox L (m+1) C) (e : x ∈ C) (s : C ⊆ A) : C ∈ T :=
      mem_filter.mpr ⟨mem_powerset.mpr s,b,e⟩
    have iff (C) (b : IsBox L (m+1) C) : part L A x T C ↔ C ⊆ A := by
      refine ⟨fun h => h.elim (fun s => s.trans (erase_subset _ _)) (fun e => (ht _ e).2.2),?_⟩
      intro s
      by_cases e : x ∈ C
      · exact .inr (hall _ b e s)
      · exact .inl (subset_erase.mpr ⟨s,e⟩)
    have e : Allowed L (m+1) (part L A x T) = Allowed L (m+1) (fun C => C ⊆ A) := by
      funext u v
      exact propext (and_congr_right fun h => and_congr (iff _ h.1) (iff _ h.2.1))
    rw [← e]
    exact part_fills L ha hx hn hm base T ht (fun _ => hall)

theorem cube_fills (m : ℕ) :
    Fills m (Set.univ : Set (Realization (Faces L m))) Set.univ := by
  cases m with
  | zero => exact fun k hk => (Nat.not_lt_zero _ hk).elim
  | succ m =>
    intro k hk f cf _
    obtain ⟨B,hB⟩ := compact_support (isCompact_range cf)
    obtain ⟨A,ha,sub⟩ := ideal_exists L (B.biUnion id)
    have s (t) (C) (hc : C ∈ supp (f t)) : C ⊆ A := fun _ he =>
      sub (mem_biUnion.mpr ⟨C,hB _ (Set.mem_range_self t) hc,he⟩)
    have ok (t) (u) (hu : u ∈ supp (f t)) (v) (hv : v ∈ supp (f t)) :
        Allowed L (m+1) (fun C => C ⊆ A) u v :=
      ⟨pair_of_mem _ hu hv,s t _ hu,s t _ hv⟩
    obtain ⟨y,H,cH,e,f⟩ := Simplex.enlarge cf ok (fun _ _ h => h.1) (ideal_fills L m A ha) hk
    exact ⟨y,H,cH,e,f,fun _ => Set.mem_univ _⟩
end
end Schesler.Wall
