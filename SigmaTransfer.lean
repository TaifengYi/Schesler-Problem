/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution

@[expose] public section

open Function Topology

namespace Schesler

noncomputable section

variable {J K Y Z : Type} [Group J] [Group K] [TopologicalSpace Y] [TopologicalSpace Z]
    {cw : CWComplex (Set.univ : Set Y)} {r : K → Y → Y} {m : ℕ} {χ : K → ℝ}

/-- A finite colouring provides a finite type of occupied colours with chosen representatives.
It is important that this works even for an empty set of cells. -/
theorem orbitReps {A : Type} {R : A → A → Prop} (h : Few R) :
    ∃ (I : Type) (_ : Finite I) (a : I → A) (c : A → I), ∀ x, R (a (c x)) x := by
  obtain ⟨k, f, hf⟩ := h
  let e := Set.rangeFactorization f
  have he : Surjective e := Set.rangeFactorization_surjective
  exact ⟨_, inferInstance, surjInv he, e, fun x =>
    hf _ _ (congrArg Subtype.val (surjInv_eq he (e x)))⟩

/-- Restriction of a character to any finite-index image is again nonzero. -/
theorem RealCharacter.finiteIndex (hc : RealCharacter K χ)
    (ι : J →* K) (hi : ι.range.index ≠ 0) :
    RealCharacter J (fun j => χ (ι j)) := by
  obtain ⟨ha, x, hx⟩ := hc
  obtain ⟨n, hn, _, y, hy⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi x
  refine ⟨fun g h => by simp only [map_mul, ha], y, ?_⟩
  have hp (k : ℕ) : χ (x ^ k) = (k : ℝ) * χ x := by
    induction k with
    | zero =>
      have h := ha 1 1
      rw [one_mul] at h
      rw [pow_zero, Nat.cast_zero, zero_mul]
      linarith
    | succ k ih => rw [pow_succ, ha, ih, Nat.cast_succ, add_mul, one_mul]
  change χ (ι y) ≠ 0
  rw [hy, hp]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hx

/-- A finite-index subgroup has finitely many orbits on each dimension of cells.
Split each original colour by the right coset of its transporter. -/
theorem FiniteCellAction.restrict (hr : FiniteCellAction K cw r)
    (ι : J →* K) (hinj : Injective ι) (hi : ι.range.index ≠ 0) :
    FiniteCellAction J cw (fun g => r (ι g)) := by
  classical
  obtain ⟨h1, hm, hc, free, proper, cell, orb⟩ := hr
  refine ⟨fun y => by simp only [map_one,h1],fun a b y => by simp only [map_mul,hm],
    fun a => hc (ι a),fun a y hy => hinj ((free _ y hy).trans (map_one ι).symm),
    fun S hS => (proper S hS).preimage hinj.injOn,fun a => cell (ι a),fun n => ?_⟩
  obtain ⟨I, inst, a, c, hrep⟩ := orbitReps (orb n)
  choose g hg using hrep
  let : Finite (K ⧸ ι.range) := Subgroup.index_ne_zero_iff_finite.mp hi
  let := Fintype.ofFinite (I × (K ⧸ ι.range))
  let code (i : cw.cell n) := (c i, (↑((g i)⁻¹) : K ⧸ ι.range))
  let e := Fintype.equivFin (I × (K ⧸ ι.range))
  refine ⟨_, fun i => e (code i), fun i j h => ?_⟩
  have h' : code j = code i := e.injective h.symm
  have hci : c j = c i := congrArg Prod.fst h'
  have hco : (↑((g j)⁻¹) : K ⧸ ι.range) = ↑((g i)⁻¹) := congrArg Prod.snd h'
  obtain ⟨u, hu⟩ := QuotientGroup.eq.mp hco
  refine ⟨u, fun x hx => ?_⟩
  have hj := hg j x hx
  rw [hci] at hj
  simp only [hu, inv_inv, ← hg i x hx, ← hm, inv_mul_cancel_right, hj]

/-- Restriction in geometric Sigma, in every degree, on the original CW witness. -/
theorem InSigma.restrict (hs : InSigma K χ m)
    (ι : J →* K) (hinj : Injective ι) (hi : ι.range.index ≠ 0) :
    InSigma J (fun j => χ (ι j)) m := by
  obtain ⟨hc, h⟩ := hs
  refine ⟨hc.finiteIndex ι hi, ?_⟩
  rcases h with hz|⟨Y,tY,t2,cw,r,u,hY,hd,hf,hr,hu,he,hfill⟩
  · exact Or.inl hz
  exact Or.inr ⟨Y,tY,t2,cw,(fun g => r (ι g)),u,hY,hd,hf,hr.restrict ι hinj hi,
    hu,fun g => he (ι g),hfill⟩

/-- A bounded-dimensional action with finite cell orbits has a compact set meeting
every orbit. No local compactness or local finiteness assumption is required. -/
theorem FiniteCellAction.compact_reps (hr : FiniteCellAction K cw r)
    (hd : ∀ i > m, IsEmpty (cw.cell i)) :
    ∃ S : Set Y, IsCompact S ∧ ∀ y : Y, ∃ g : K, ∃ x ∈ S, r g x = y := by
  classical
  have horb := hr.2.2.2.2.2.2
  choose I inst a c rep using fun n : Fin (m+1) => orbitReps (horb n.val)
  let (n : Fin (m+1)) : Finite (I n) := inst n
  let C (n : Fin (m+1)) (i : I n) := (CWComplex.closedCell (C := (Set.univ : Set Y))) n.val (a n i)
  refine ⟨⋃ n, ⋃ i, C n i, isCompact_iUnion fun n =>
    isCompact_iUnion fun i => CWComplex.isCompact_closedCell, fun y => ?_⟩
  have hy : y ∈ (Set.univ : Set Y) := Set.mem_univ _
  rw [← CWComplex.union (C := (Set.univ : Set Y))] at hy
  obtain ⟨n, hy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨i, x, hx, hxy⟩ := Set.mem_iUnion.mp hy
  have hn : n < m+1 := Nat.lt_succ_of_le (le_of_not_gt fun h => (hd n h).false i)
  let k : Fin (m+1) := ⟨n, hn⟩
  obtain ⟨g,hg⟩ := rep k i
  exact ⟨g, _, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨c k i, x, hx, rfl⟩⟩,
    (hg x hx).trans hxy⟩

end
end Schesler
