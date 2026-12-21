/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownCW
public import BrownDelete

@[expose] public section


open Function Topology Metric Schesler.FlagSpace Schesler.Prism Set
namespace Schesler.DyadicAction.Forest.Stein
noncomputable section

abbrev Level (N : ℕ) := Realization (AtMost 1 N)
abbrev ht (x : Point 1) := height (x.val 0)
variable {N k m : ℕ}

private theorem same_height {x y : Point 1} (h : Related x y) (he : ht x = ht y) :
    x = y := by
  apply point_ext
  funext j
  have a : j = 0 := Subsingleton.elim _ _
  subst j
  have hy {x y : Vertex} (le : x ≤ y) (eq : height x = height y) : x = y :=
    le.eq_of_not_lt fun lt => (height_strict lt).ne eq
  rcases h with h|h
  · exact hy (refines_of_parallel h 0) he
  · exact (hy (refines_of_parallel h 0) he.symm).symm

/-- At a given height distinct top vertices are never adjacent. A push
off one of them cannot bring back any other vertex of the same height. -/
private theorem remove_top
    (hf : ∀ x : Point 1, ht x = N →
      Nonempty (Realization (link (AtMost 1 N) x)) ∧
      Fills m (univ : Set (Realization (link (AtMost 1 N) x))) univ)
    (hk : k ≤ m) (C : Finset (Point 1)) {f : Disk k → Level N} (cf : Continuous f)
    (hb : ∀ t, (supp (f (inc t))).card ≤ m+1 ∧ ∀ z ∈ supp (f (inc t)), ht z < N)
    (hC : ∀ p, ∀ z ∈ supp (f p), ht z = N → z ∈ C) :
    ∃ g : Disk k → Level N, Continuous g ∧ (∀ t, g (inc t) = f (inc t)) ∧
      ∀ p, ∀ z ∈ supp (g p), ht z < N := by
  classical
  induction C using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f,cf,fun _ => rfl,fun p z hz => ?_⟩
    have hle : ht z ≤ N := (pair_of_mem _ hz hz).2.1 0
    exact lt_of_le_of_ne hle fun e => Finset.notMem_empty _ (hC p z hz e)
  | @insert x C _ ih =>
    by_cases hx : ht x = N
    · obtain ⟨ne,ff⟩ := hf x hx
      obtain ⟨g,cg,ge,gs⟩ := delete_vertex x ne ff hk cf (fun t =>
        ⟨fun e => ((hb t).2 x e).ne hx,(hb t).1⟩)
      have hg : ∀ p, ∀ z ∈ supp (g p), ht z = N → z ∈ C := by
        intro p z hz he
        have hn : z ≠ x := by rintro rfl; exact (gs p).1 hz
        rcases (gs p).2 z hz with r|⟨q,hq⟩
        · exact False.elim (hn (same_height r.1 (he.trans hx.symm)))
        exact (Finset.mem_insert.mp (hC q z hq he)).resolve_left hn
      obtain ⟨v,cv,ev,hv⟩ := ih cg (fun t => by rw [ge]; exact hb t) hg
      exact ⟨v,cv,fun t => (ev t).trans (ge t),hv⟩
    · apply ih cf hb
      intro p z hz he
      exact (Finset.mem_insert.mp (hC p z hz he)).resolve_left fun e => hx (e ▸ he)

def ConnectedLinks (m : ℕ) : Prop :=
  ∀ N : ℕ, 3*m+3 ≤ N → ∀ x : Point 1, ht x = N →
    Nonempty (Realization (link (AtMost 1 N) x)) ∧
    Fills m (univ : Set (Realization (link (AtMost 1 N) x))) univ

private theorem descend (hf : ConnectedLinks m) (hk : k ≤ m) (hN : 3*m+3 ≤ N)
    {f : Disk k → Level N} (cf : Continuous f)
    (hb : ∀ t, (supp (f (inc t))).card ≤ m+1 ∧ ∀ z ∈ supp (f (inc t)), ht z ≤ 3*m+3) :
    ∃ g : Disk k → Level (3*m+3), Continuous g ∧ ∀ t, (g (inc t)).eval = (f (inc t)).eval := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨f,cf,fun _ => rfl⟩
  | succ N hN ih =>
    obtain ⟨C,hC⟩ := compact_support (isCompact_range cf)
    obtain ⟨g,cg,ge,hg⟩ := remove_top (hf _ (Nat.le_succ_of_le hN)) hk C cf
      (fun t => ⟨(hb t).1,fun z hz => Nat.lt_succ_of_le (((hb t).2 z hz).trans hN)⟩)
      (fun t z hz _ => hC _ (mem_range_self t) hz)
    have gl (t) : ∀ z ∈ supp (g t), Bounded N z := by
      intro z hz i
      rw [Subsingleton.elim i 0]
      exact Nat.le_of_lt_succ (hg _ _ hz)
    have ok (t) : ∀ x ∈ supp (g t), ∀ y ∈ supp (g t), AtMost 1 N x y :=
      fun x hx y hy => ⟨(pair_of_mem _ hx hy).1,gl t x hx,gl t y hy⟩
    obtain ⟨v,cv,ve⟩ := ih (continuous_recast _ cg ok)
      (fun t => by simp only [supp_recast,ge]; exact hb t)
    exact ⟨v,cv,fun t => (ve t).trans (congrArg Realization.eval (ge t))⟩

/-- In a sufficiently high finite level, any sphere below the chosen
dimension bounds a disk. Its ambient filling has finite vertex support,
so the downward removal of maximal vertices terminates. -/
theorem bounded_fills (hf : ConnectedLinks m) :
    Fills m (univ : Set (Level (3*m+3))) univ := by
  apply fills_of_low
  intro k hk f cf small
  have mem (t) : ∀ u ∈ supp (f t), ∀ v ∈ supp (f t), Related u v :=
    fun _ hu _ hv => (pair_of_mem _ hu hv).1
  let a t := recast Related (f t) (mem t)
  have ca : Continuous a := continuous_recast _ cf mem
  obtain ⟨u,cu,eu⟩ := fills_disk ⟨vertex (base 1) (Or.inl (parallel_refl _))⟩
    (ambient_fills m) hk a ca
  obtain ⟨C,hC⟩ := compact_support (isCompact_range cu)
  let N := max (3*m+3) (C.sup ht)
  have le (t) : ∀ z ∈ supp (u t), Bounded N z := by
    intro z hz i
    rw [Subsingleton.elim i 0]
    exact le_trans (Finset.le_sup (f := ht) (hC _ (mem_range_self t) hz)) (le_max_right _ _)
  have ok (t) : ∀ x ∈ supp (u t), ∀ y ∈ supp (u t), AtMost 1 N x y :=
    fun x hx y hy => ⟨pair_of_mem _ hx hy,le t x hx,le t y hy⟩
  let b t := recast (AtMost 1 N) (u t) (ok t)
  have sb (t) : supp (b (inc t)) = supp (f t) := by
    have e : u (inc t) = a t := eu t
    unfold b
    rw [supp_recast,e]
    exact supp_recast _ _ _
  obtain ⟨g,cg,ge⟩ := descend hf hk (le_max_left _ _) (f := b) (continuous_recast _ cu ok)
    (fun t => by
      rw [sb]
      exact ⟨(small t).trans (Nat.succ_le_succ hk.le),fun z hz => (pair_of_mem _ hz hz).2.1 0⟩)
  have eg (t) : g (inc t) = f t := by
    apply FlagSpace.ext
    exact congrFun ((ge t).trans (congrArg Realization.eval (eu t)))
  let p (a : unitInterval × Lowering.Sph k) : Disk (k+1) := ⟨(1 - a.1.val) • a.2.val, by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr a.1.property.2),
      mem_sphere_zero_iff_norm.mp a.2.property,mul_one]
    exact sub_le_self _ a.1.property.1⟩
  have cp : Continuous p :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  let o : Disk (k+1) := ⟨0,mem_closedBall_self zero_le_one⟩
  refine ⟨g o,g ∘ p,cg.comp cp,?_,?_⟩
  · intro x
    have ex : p (0,x) = inc x := Subtype.ext (by
      change (1 - (0 : ℝ)) • x.val = x.val
      rw [sub_zero,one_smul])
    exact (congrArg g ex).trans (eg x)
  · intro x
    exact congrArg g (show p (1,x) = o from Subtype.ext (by
      change (1 - (1 : ℝ)) • x.val = 0
      rw [sub_self,zero_smul]))

theorem brown_from_links (hf : ∀ m, ConnectedLinks m) : AllF (Fin 1 → F) :=
  fun m => finite_of_level (by omega) (bounded_fills (hf m))

end
end Schesler.DyadicAction.Forest.Stein
