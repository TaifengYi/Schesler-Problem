/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeLevel
public import CubeAlgebra
public import SimplexSkeleton

@[expose] public section


open Finset

namespace Schesler.Wall
noncomputable section
open FlagSpace
open scoped Classical
variable {H V : Type} [Group H] (L : GraphAction H V)

/-- At a vertex, cofaces indexed by all subsets of at most m mutually commuting
directions have as their link the order complex of a simplex skeleton. -/
theorem singleton_link [LinearOrder (Finset (RAAG L))] {m : ℕ}
    {P : Finset (RAAG L) → Prop} {x : RAAG L} {D : Set (V × Bool)}
    (hm : 0 < m) (hd : D.Nonempty)
    (hed : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → L.edge a.1 b.1)
    (hp : ∀ C : Finset (RAAG L), (IsBox L m C ∧ P C ∧ x ∈ C) ↔
      ∃ s : Finset (V × Bool), (↑s : Set (V × Bool)) ⊆ D ∧ s.card ≤ m ∧ C = box L x s) :
    Nonempty (Realization (link (Allowed L m P) {x})) ∧
    Fills (m-1) (Set.univ : Set (Realization (link (Allowed L m P) {x}))) Set.univ := by
  let : LinearOrder ↥D := linearOrderOfSTO WellOrderingRel
  let : Nonempty ↥D := hd.to_subtype
  let e : D ↪ V × Bool := Function.Embedding.subtype (· ∈ D)
  let g (u : Finset D) := box L x (u.map e)
  have sub (u : Finset D) : (↑(u.map e) : Set (V × Bool)) ⊆ D := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_map.mp ha
    exact b.property
  have compat (u : Finset D) : Compatible L (u.map e) :=
    fun a ha b hb => hed a (sub u ha) b (sub u hb)
  have sub_iff (u v : Finset D) : g u ⊆ g v ↔ u ⊆ v :=
    (box_subset_iff L (x := x) (compat u) (compat v)).trans map_subset_map
  have hx : IsBox L m {x} ∧ P {x} ∧ x ∈ ({x} : Finset _) :=
    (hp _).mpr ⟨∅,by simp,by simp,(box_empty L x).symm⟩
  have forward (u : Finset D) (nu : u.Nonempty) (cu : u.card ≤ m) :
      g u ≠ {x} ∧ Allowed L m P (g u) {x} := by
    have hu := (hp (g u)).mpr ⟨u.map e,sub u,by rwa [card_map],rfl⟩
    refine ⟨?_,⟨hu.1,hx.1,.inr (singleton_subset_iff.mpr hu.2.2)⟩,hu.2.1,hx.2.1⟩
    intro he
    have h : x * word L (u.map e) ∈ ({x} : Finset _) :=
      he ▸ (show x * word L (u.map e) ∈ g u from end_mem_box L x _)
    exact end_ne L x (compat u) (map_nonempty.mpr nu) (mem_singleton.mp h)
  have back (C : Finset (RAAG L)) (h : C ≠ {x} ∧ Allowed L m P C {x}) :
      ∃ u : Finset D, u.Nonempty ∧ u.card ≤ m ∧ g u = C := by
    have hxC : x ∈ C := by
      rcases h.2.1.2.2 with sc|sc
      · obtain ⟨y,s,_,_,rfl⟩ := h.2.1.1
        have e := mem_singleton.mp (sc (mem_box L y s))
        exact e ▸ mem_box L y s
      · exact singleton_subset_iff.mp sc
    obtain ⟨s,hs,cs,es⟩ := (hp C).mp ⟨h.2.1.1,h.2.2.1,hxC⟩
    let u : Finset D := s.subtype (· ∈ D)
    have ue : u.map e = s := (subtype_map (· ∈ D)).trans
      (filter_eq_self.mpr fun _ ha => hs ha)
    refine ⟨u,?_,by rw [← card_map (f := e),ue]; exact cs,by unfold g; rw [ue,← es]⟩
    apply (map_nonempty (f := e)).mp
    rw [ue]
    exact ne_empty_iff_nonempty.mp fun he => h.1 (es.trans (by rw [he,box_empty]))
  let f (C : Finset (RAAG L)) := if h : C ≠ {x} ∧ Allowed L m P C {x}
    then (back C h).choose else ∅
  have fe (C) (h : C ≠ {x} ∧ Allowed L m P C {x}) :
      (f C).Nonempty ∧ (f C).card ≤ m ∧ g (f C) = C := by
    simp only [f,dite_eq_left h]
    exact (back C h).choose_spec
  have hf (C B) (h : link (Allowed L m P) {x} C B) : simplexRel D m (f C) (f B) := by
    obtain ⟨nc,cc,ec⟩ := fe C ⟨h.2.1,h.2.2.2.1⟩
    obtain ⟨nb,cb,eb⟩ := fe B ⟨h.2.2.1,h.2.2.2.2⟩
    refine ⟨nc,nb,cc,cb,?_⟩
    rw [← sub_iff,← sub_iff (f B),ec,eb]
    exact h.1.1.2.2
  have hg (u v) (h : simplexRel D m u v) : link (Allowed L m P) {x} (g u) (g v) := by
    obtain ⟨nu,au⟩ := forward u h.1 h.2.2.1
    obtain ⟨nv,av⟩ := forward v h.2.1 h.2.2.2.1
    exact ⟨⟨⟨au.1.1,av.1.1,h.2.2.2.2.imp (sub_iff _ _).mpr (sub_iff _ _).mpr⟩,
      au.2.1,av.2.1⟩,nu,nv,au,av⟩
  refine ⟨?_,fills_retract f g hf hg (fun C h => (fe C ⟨h.2.1,h.2.2.2.1⟩).2.2)
    (simplex_fills hm)⟩
  let d := Classical.arbitrary ↥D
  have h : simplexRel D m {d} {d} := by
    simp [simplexRel]
    omega
  exact ⟨vertex _ (hg _ _ h)⟩

end
end Schesler.Wall
