/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import QuotientAction
public import QuotientCW
public import CoverCW
public import SphereLower
public import SigmaTransfer

@[expose] public section


open Function Topology Metric Set
namespace Schesler
noncomputable section

/-- For an action permuting the parameterized cells, freeness implies
that compact sets have finite transporters. Indeed, a compact set meets
only finitely many open cells, and at most one group element can send a
given cell to a given cell, as seen from their centres. -/
theorem proper_of_free_cells {G E : Type} [Group G] [TopologicalSpace E] [T2Space E]
    (cw : CWComplex (univ : Set E)) (r : G → E → E)
    (h1 : ∀ x, r 1 x = x) (hm : ∀ g h x, r (g*h) x = r g (r h x))
    (_hc : ∀ g, Continuous (r g)) (hf : ∀ g x, r g x = x → g = 1)
    (ht : ∀ g n (i : cw.cell n), ∃ j : cw.cell n,
      ∀ x ∈ closedBall 0 1, r g (cw.map n i x) = cw.map n j x) :
    ∀ K : Set E, IsCompact K → {g | ∃ x ∈ K, r g x ∈ K}.Finite := by
  intro K hK
  let S := {c : Σ n, cw.cell n | (K ∩ cw.map c.1 c.2 '' ball 0 1).Nonempty}
  have hs : S.Finite := Lowering.compact_cells (cw:=cw) hK
  let z (c : Σ n, cw.cell n) := cw.map c.1 c.2 0
  have single (a b : Σ n, cw.cell n) : {g | r g (z a) = z b}.Subsingleton := by
    intro g hg h hh
    have e : r g (z a) = r h (z a) := (show r g (z a) = z b from hg).trans
      (show r h (z a) = z b from hh).symm
    exact (inv_mul_eq_one.mp (hf (h⁻¹*g) (z a) (by rw [hm,e,← hm,inv_mul_cancel,h1]))).symm
  have fin : (⋃ a ∈ S, ⋃ b ∈ S, {g | r g (z a) = z b}).Finite :=
    hs.biUnion fun a _ => hs.biUnion fun b _ => (single a b).finite
  apply fin.subset
  rintro g ⟨x,hx,hgx⟩
  have h := (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set E))).symm ▸ mem_univ x
  obtain ⟨n,i,t,hb,rfl⟩ := mem_iUnion₂.mp h
  obtain ⟨j,hj⟩ := ht g n i
  have hi : (⟨n,i⟩ : Σ n, cw.cell n) ∈ S := ⟨_,hx,t,hb,rfl⟩
  have hj' : (⟨n,j⟩ : Σ n, cw.cell n) ∈ S :=
    ⟨_,hgx,t,hb,(hj _ (ball_subset_closedBall hb)).symm⟩
  exact mem_iUnion₂.mpr ⟨_,hi,mem_iUnion₂.mpr ⟨_,hj',hj _ (mem_closedBall_self zero_le_one)⟩⟩

/-- The CW definition of type Fₘ is equivalent to the free action
criterion on a contractible Hausdorff CW complex with finitely many
orbits of cells in every dimension up to and including m. -/
theorem typeF_iff_action (G : Type) [Group G] (m : ℕ) :
    TypeF G m ↔ ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : ContractibleSpace E)
      (cw : CWComplex (univ : Set E)) (r : G → E → E),
      (∀ x, r 1 x = x) ∧ (∀ g h x, r (g*h) x = r g (r h x)) ∧
      (∀ g, Continuous (r g)) ∧ (∀ g x, r g x = x → g = 1) ∧
      (∀ K : Set E, IsCompact K → {g | ∃ x ∈ K, r g x ∈ K}.Finite) ∧
      (∀ g n (i : cw.cell n), ∃ j : cw.cell n, ∀ x ∈ closedBall 0 1,
        r g (cw.map n i x) = cw.map n j x) ∧
      (∀ n ≤ m, Few (fun i j : cw.cell n => ∃ g, ∀ x ∈ closedBall 0 1,
        r g (cw.map n i x) = cw.map n j x)) := by
  constructor
  · rintro ⟨Y,ty,hy,_,c,fin,⟨y,⟨e⟩⟩,E,te,ce,p,hp,hc⟩
    obtain ⟨t2,r,h1,hm,hr,hf,hk,he,ht⟩ := cover_action y e p hp hc
    obtain ⟨d,hd,ho⟩ := cover_cw c p hp hc r h1 hm hr hf hk he ht
    exact ⟨E,te,t2,ce,d,r,h1,hm,hr,hf,hk,hd,fun n hn => ho n (fin n hn)⟩
  · rintro ⟨E,te,t2,ce,d,r,h1,hm,hr,hf,hk,hd,ho⟩
    obtain ⟨Y,ty,hy,p,hp,hc,rel,fg⟩ := cellular_cover_quotient d r h1 hm hr hf hk hd
    obtain ⟨c,fin⟩ := quotient_cw d p (hc.isQuotientMap hp) r rel hd
    exact ⟨Y,ty,hy,hp.connectedSpace hc.continuous,c,fun n hn => fin n (ho n hn),fg,
      E,te,ce,p,hp,hc⟩


/-- Finite-index descent, allowing a separate CW witness for each
degree. Restrict the action and refine each orbit by right cosets. -/
theorem TypeF.restrict {J K : Type} [Group J] [Group K] {m : ℕ} (h : TypeF K m)
    (ι : J →* K) (hi : Injective ι) (hf : ι.range.index ≠ 0) : TypeF J m := by
  classical
  obtain ⟨E,te,t2,ce,cw,r,h1,hm,hr,hfree,hk,ht,hfew⟩ := (typeF_iff_action K m).mp h
  refine (typeF_iff_action J m).mpr ⟨E,te,t2,ce,cw,fun g => r (ι g),
    fun x => by simp only [map_one,h1],fun g h x => by simp only [map_mul,hm],
    fun g => hr (ι g),fun g x hx => hi ((hfree _ _ hx).trans (map_one ι).symm),
    fun S hS => (hk S hS).preimage hi.injOn,fun g => ht (ι g),?_⟩
  intro n hn
  obtain ⟨I,_,a,c,hc⟩ := orbitReps (hfew n hn)
  choose g hg using hc
  let : Finite (K ⧸ ι.range) := Subgroup.index_ne_zero_iff_finite.mp hf
  let := Fintype.ofFinite (I × (K ⧸ ι.range))
  let code (i : cw.cell n) := (c i, (↑((g i)⁻¹) : K ⧸ ι.range))
  let e := Fintype.equivFin (I × (K ⧸ ι.range))
  refine ⟨_,fun i => e (code i),fun i j h => ?_⟩
  have eq : code j = code i := e.injective h.symm
  have ec : c j = c i := congrArg Prod.fst eq
  have eg : (↑((g j)⁻¹) : K ⧸ ι.range) = ↑((g i)⁻¹) := congrArg Prod.snd eq
  obtain ⟨u,hu⟩ := QuotientGroup.eq.mp eg
  refine ⟨u,fun x hx => ?_⟩
  have hj := hg j x hx
  rw [ec] at hj
  simp only [hu,inv_inv,← hg i x hx,← hm,inv_mul_cancel_right,hj]

end
end Schesler
