/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeLevel
public import CubeHull
public import BrownMatching

@[expose] public section


open Function Topology Metric Schesler.FlagSpace Finset

namespace Schesler.Wall
noncomputable section

variable {H V : Type} [Group H] (L : GraphAction H V) [LinearOrder (Finset (RAAG L))]
  {m : ℕ} {P : Finset (RAAG L) → Prop} {x : RAAG L} {C : Finset (RAAG L)}

/-- Every surviving subface may be enlarged toward the vertex opposite
the one removed. On larger faces this operation is the identity. -/
theorem face_link_of_hull (hc : IsBox L m C) (hp : P C) (hx : x ∈ C)
    (hs : ∀ D : Finset (RAAG L), D ⊂ C → (P D ↔ x ∉ D))
    (y : RAAG L) (hy : y ∈ C) (hne : y ≠ x) (hyb : IsBox L m {y})
    (hull : ∀ D, IsBox L m D → D ⊆ C → x ∉ D →
      ∃ E, IsBox L m E ∧ D ⊆ E ∧ E ⊆ C ∧ x ∉ E ∧ y ∈ E ∧
        ∀ W, IsBox L m W → W ⊆ C → D ⊆ W → y ∈ W → E ⊆ W) :
    Nonempty (Realization (link (Allowed L m P) C)) ∧
    ∀ n : ℕ, Fills n (Set.univ : Set (Realization (link (Allowed L m P) C))) Set.univ := by
  let R := link (Allowed L m P) C
  let A (D : Finset (RAAG L)) := D ≠ C ∧ Allowed L m P D C
  have sym (D E) (h : R D E) : R E D :=
    ⟨allowed_symm L _ _ _ _ h.1,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩
  have left {D E} (h : R D E) : A D := ⟨h.2.1,h.2.2.2.1⟩
  have mk {D E} (h : A D) (k : A E) (c : D ⊆ E ∨ E ⊆ D) : R D E :=
    ⟨⟨⟨h.2.1.1,k.2.1.1,c⟩,h.2.2.1,k.2.2.1⟩,h.1,k.1,h.2,k.2⟩
  have sub {D} (h : IsBox L m D) (k : D ⊆ C) (e : x ∉ D) : A D := by
    have l : D ⊂ C := ⟨k,fun q => e (q hx)⟩
    exact ⟨l.ne,⟨h,hc,.inl k⟩,(hs _ l).mpr e,hp⟩
  have ay : A {y} := sub hyb (singleton_subset_iff.mpr hy) (fun h => hne (mem_singleton.mp h).symm)
  have ex (D : Finset (RAAG L)) : ∃ E, A D →
      A E ∧ D ⊆ E ∧ y ∈ E ∧ (C ⊆ D → E = D) ∧
      ∀ W, A W → D ⊆ W → y ∈ W → E ⊆ W := by
    by_cases ha : A D
    · rcases ha.2.1.2.2 with h|h
      · have l : D ⊂ C := ssubset_iff_of_subset h |>.mpr
          ⟨x,hx,(hs D ⟨h,fun k => ha.1 (Subset.antisymm h k)⟩).mp ha.2.2.1⟩
        obtain ⟨E,hE,k,b,e,f,g⟩ := hull D ha.2.1.1 h ((hs D l).mp ha.2.2.1)
        refine ⟨E,fun _ => ⟨sub hE b e,k,f,fun q => (l.2 q).elim,?_⟩⟩
        intro W hW d w
        rcases hW.2.1.2.2 with a|a
        · exact g W hW.2.1.1 a d w
        · exact b.trans a
      · exact ⟨D,fun _ => ⟨ha,Subset.refl _,h hy,fun _ => rfl,fun _ _ u _ => u⟩⟩
    · exact ⟨D,fun h => (ha h).elim⟩
  choose φ hφ using ex
  have mono {D E} (h : A D) (k : A E) (l : D ⊆ E) : φ D ⊆ φ E :=
    (hφ _ h).2.2.2.2 _ (hφ _ k).1 (l.trans (hφ _ k).2.1) (hφ _ k).2.2.1
  have maps (D E) (h : A D) (k : A E) (e : R D E) : R (φ D) (φ E) :=
    mk (hφ _ h).1 (hφ _ k).1 (e.1.1.2.2.imp (mono h k) (mono k h))
  have cross (D E) (h : A D) (_ : A E) (e : R D E)
      (he : C.card - D.card ≤ C.card - E.card) : R (φ D) E := by
    by_cases b : C ⊆ D
    · rw [(hφ _ h).2.2.2.1 b]
      exact e
    have hd : D.card < C.card := card_lt_card ⟨h.2.1.2.2.resolve_right b,b⟩
    have k : E ⊆ D := by
      rcases e.1.1.2.2 with j|j
      · exact (eq_of_subset_of_card_le j (by omega)).symm.subset
      · exact j
    exact mk (hφ _ h).1 (left (sym _ _ e)) (.inr (k.trans (hφ _ h).2.1))
  let z : Realization R := vertex {y} (mk ay ay (.inl (Subset.refl _)))
  refine ⟨⟨z⟩,?_⟩
  intro n k _ f cf _
  obtain ⟨U,cU,u0,u1⟩ := rank_homotopy sym A (fun D => C.card - D.card) (C.card+1)
    φ maps cross cf (fun t D h =>
      ⟨left (pair_of_mem _ h h),Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)
  let g t := U (1,t)
  have cg : Continuous g := cU.comp (continuous_const.prodMk continuous_id)
  have adj (t) (D) (h : D ∈ supp (g t)) : R {y} D := by
    obtain ⟨E,hE,rfl⟩ := mem_image.mp (u1 t h)
    have h' := hφ E (left (pair_of_mem _ hE hE))
    exact mk ay h'.1 (.inl (singleton_subset_iff.mpr h'.2.2.1))
  have hz {D} (h : D ∈ supp z) : D = {y} := vertex_support _ _ h
  obtain ⟨K,cK,k0,k1,_⟩ := blend cg (continuous_const (y:=z)) (by
    intro t D hD E hE
    rcases mem_union.mp hD with hD|hD <;> rcases mem_union.mp hE with hE|hE
    · exact pair_of_mem _ hD hE
    · rw [hz hE]
      exact sym _ _ (adj _ _ hD)
    · rw [hz hD]
      exact adj _ _ hE
    · exact pair_of_mem _ hD hE)
  obtain ⟨W,cW,w0,w1,_⟩ := join_controlled (h:=fun _ => 0) (u:=0) U K cU cK
    (fun t => (k0 t).symm) (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨z,W,cW,fun t => (w0 t).trans (u0 t),fun t => (w1 t).trans (k1 t),
    fun _ => Set.mem_univ _⟩
/-- The link of a nontrivial cube during deletion at a distinguished vertex
is contractible up to all required dimensions. -/
theorem face_link (hc : IsBox L m C) (hp : P C) (hx : x ∈ C) (hn : C ≠ {x})
    (hs : ∀ D : Finset (RAAG L), D ⊂ C → (P D ↔ x ∉ D)) :
    Nonempty (Realization (link (Allowed L m P) C)) ∧
    Fills (m-1) (Set.univ : Set (Realization (link (Allowed L m P) C))) Set.univ := by
  have hc' := hc
  obtain ⟨a,s,ha,hm,he⟩ := hc'
  obtain ⟨t,ht,eq,eb⟩ := box_rebase L ha (he ▸ hx : x ∈ box L a s)
  have hct : C = box L x t := he.trans eb
  have hn' : t.Nonempty := Finset.ne_empty_iff_nonempty.mp
    (fun e => hn (by rw [hct,e,box_empty]))
  have hm' : t.card ≤ m := eq.le.trans hm
  clear he
  subst C
  obtain ⟨ne,hf⟩ := face_link_of_hull L hc hp hx hs (x * word L t)
    (end_mem_box L x t) (end_ne L x ht hn') (isBox_singleton L _ _)
    (fun _ hd hsub hneg => exists_hull L ht hm' hd hsub hneg)
  exact ⟨ne,hf _⟩

end
end Schesler.Wall
