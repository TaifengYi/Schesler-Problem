/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsMesh
public import RipsDiagram

@[expose] public section


namespace Schesler.Rips
noncomputable section

variable {I R : Type} [Fintype I] [CommRing R]

private theorem face_cv (l : List I) : Convex ℝ (Face l) := by
  rintro x ⟨x0,x1,xl⟩ y ⟨y0,y1,yl⟩ a b ha hb he
  refine ⟨fun i => add_nonneg (mul_nonneg ha (x0 i)) (mul_nonneg hb (y0 i)),?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,x1,y1,mul_one,he]
  · intro i hi
    by_contra hn
    have hx : x i = 0 := by_contra fun e => hn (xl i e)
    have hy : y i = 0 := by_contra fun e => hn (yl i e)
    simp [hx,hy] at hi

private theorem face_ne {l : List I} (h : 0 < l.length) : (Face l).Nonempty := by
  classical
  cases l with
  | nil => simp at h
  | cons i t =>
    refine ⟨fun j => if j = i then 1 else 0,fun j => ?_,by simp,?_⟩
    · by_cases hj : j = i <;> simp [hj]
    · intro j hj
      by_cases e : j = i
      · simp [e]
      simp [e] at hj

omit [Fintype I] in
/-- Equality on codimension-one faces suffices for equality on the boundary. -/
theorem bd_ext {Y : Type} {p q : Chain I R →ₗ[R] Chain Y R} (l : List I)
    (h : ∀ t : List I, t.Sublist l → t.length+1 = l.length → p (unit t) = q (unit t)) :
    p (bd l) = q (bd l) := by
  apply chain_induction (P:=fun c => p c = q c) (bd l)
  · simp
  · intro x y hx hy; rw [map_add,map_add,hx,hy]
  · intro r x hx; rw [map_smul,map_smul,hx]
  intro t ht
  obtain ⟨hs,he⟩ := Holds.bd l t ht
  exact h t hs he

/-- Subdivision of each simplex, compatible with its boundary and with
prescribed mesh. The construction is inductive over dimensions, and
uses the mesh filling lemma inside the convex face. -/
theorem subdivide {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ u : Chain I R →ₗ[R] Chain (I → ℝ) R, u (unit []) = unit [] ∧
      ∀ l : List I, l.length ≤ N → d (u (unit l)) = u (bd l) ∧
        Controlled (fun x y => x ∈ Face l ∧ y ∈ Face l ∧ dist x y < ε) l.length (u (unit l)) := by
  induction N with
  | zero =>
    let u : Chain I R →ₗ[R] Chain (I → ℝ) R :=
      Finsupp.linearCombination R (fun _ => unit [])
    have hu : u (unit []) = unit [] := by simp [u,unit]
    refine ⟨u,hu,fun l hl => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    rw [hu]
    exact ⟨by simp [bd],Holds.unit ⟨rfl,by simp [Small]⟩⟩
  | succ n ih =>
    obtain ⟨u,hu,ihu⟩ := ih
    have fill (l : List I) (hl : l.length = n+1) :
        ∃ b : Chain (I → ℝ) R,
          Controlled (fun x y => x ∈ Face l ∧ y ∈ Face l ∧ dist x y < ε) l.length b ∧
            d b = u (bd l) := by
      have cyc : d (u (bd l)) = 0 := by
        have e : (d.comp u) (bd l) = (u.comp d) (bd l) := by
          apply bd_ext l
          intro t _ ht
          rw [LinearMap.comp_apply,LinearMap.comp_apply,d_unit]
          exact (ihu t (by omega)).1
        simpa only [LinearMap.comp_apply,d_bd,map_zero] using e
      rw [hl]
      apply mesh (face_cv l) (face_ne (by omega)) he _ cyc
      refine Holds.map (Holds.bd l) u ?_
      rintro t ⟨ht,et⟩
      have hsub : Face t ⊆ Face l :=
        fun _ h => ⟨h.1,h.2.1,fun i hi => ht.subset (h.2.2 i hi)⟩
      refine Holds.mono (ihu t (by omega)).2 ?_
      rintro z ⟨ez,hz⟩
      refine ⟨by omega,fun x hx y hy => ?_⟩
      obtain ⟨mx,my,hxy⟩ := hz x hx y hy
      exact ⟨hsub mx,hsub my,hxy⟩
    let F (l : List I) := if hl : l.length = n+1 then (fill l hl).choose else u (unit l)
    let v : Chain I R →ₗ[R] Chain (I → ℝ) R := Finsupp.linearCombination R F
    have hv (l : List I) : v (unit l) = F l := by simp [v,unit]
    have low (l : List I) (hl : l.length ≤ n) : v (unit l) = u (unit l) := by
      rw [hv]
      exact dite_eq_right (show l.length ≠ n+1 by omega)
    refine ⟨v,(low [] (Nat.zero_le _)).trans hu,fun l hl => ?_⟩
    have old : v (bd l) = u (bd l) := bd_ext l (fun t _ ht => low t (by omega))
    rw [old]
    rcases hl.eq_or_lt with e|e
    · rw [hv,show F l = _ from dite_eq_left e]
      exact (fill l e).choose_spec.symm
    · rw [low l (by omega)]
      exact ihu l (by omega)

end
end Schesler.Rips
