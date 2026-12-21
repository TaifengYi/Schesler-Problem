/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownDelete

@[expose] public section


open Set

namespace Schesler.FlagSpace
noncomputable section

/-- Comparability graph of the nonempty faces in a simplex skeleton. -/
def simplexRel (D : Type) [LinearOrder D] (m : ℕ) (u v : Finset D) :=
  u.Nonempty ∧ v.Nonempty ∧ u.card ≤ m ∧ v.card ≤ m ∧ (u ⊆ v ∨ v ⊆ u)

namespace Simplex

variable {V : Type} [LinearOrder V] {R T : V → V → Prop} {k m : ℕ}

theorem cone (m : ℕ) (x : V) (hx : R x x)
    (adj : ∀ y, R y y → R y x ∧ R x y) :
    Fills m (univ : Set (Realization R)) univ := by
  intro k _ f cf _
  have h (t) : ∀ u ∈ supp (f t) ∪ supp (vertex x hx), ∀ v ∈ supp (f t) ∪ supp (vertex x hx),
      R u v := by
    intro u hu v hv
    rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
    · exact pair_of_mem _ hu hv
    · rw [vertex_support _ _ hv]
      exact (adj _ (pair_of_mem _ hu hu)).1
    · rw [vertex_support _ _ hu]
      exact (adj _ (pair_of_mem _ hv hv)).2
    · exact pair_of_mem _ hu hv
  obtain ⟨H,cH,h0,h1,_⟩ := blend cf (continuous_const (y := vertex x hx)) h
  exact ⟨vertex x hx,H,cH,h0,h1,fun _ => mem_univ _⟩

theorem enlarge {f : Lowering.Sph k → Realization R} (cf : Continuous f)
    (h : ∀ t, ∀ u ∈ supp (f t), ∀ v ∈ supp (f t), T u v)
    (inc : ∀ u v, T u v → R u v) (ft : Fills m (univ : Set (Realization T)) univ)
    (hk : k < m) :
    ∃ y : Realization R, ∃ H : unitInterval × Lowering.Sph k → Realization R,
      Continuous H ∧ (∀ t, H (0,t) = f t) ∧ (∀ t, H (1,t) = y) := by
  obtain ⟨y,H,cH,h0,h1,_⟩ := ft k hk _ (continuous_recast T cf h) (fun _ => mem_univ _)
  have cast (u : Realization T) : ∀ i ∈ supp u, ∀ j ∈ supp u, R i j :=
    fun i hi j hj => inc _ _ (pair_of_mem _ hi hj)
  refine ⟨recast R y (cast y),_,continuous_recast R cH (fun p => cast (H p)),?_,?_⟩
  · exact fun t => ext fun w => congrArg (fun b : Realization T => b.eval w) (h0 t)
  · exact fun t => ext fun w => congrArg (fun b : Realization T => b.eval w) (h1 t)

variable {D : Type} {C x : Finset D} {N : ℕ} {d : D} {A : Finset (Finset D)}

def valid (C : Finset D) (N : ℕ) (x : Finset D) :=
  x.Nonempty ∧ x ⊆ C ∧ x.card ≤ N

def full (C : Finset D) (N : ℕ) (u v : Finset D) :=
  valid C N u ∧ valid C N v ∧ (u ⊆ v ∨ v ⊆ u)

def ok (C : Finset D) (d : D) (N : ℕ) (A : Finset (Finset D)) (u : Finset D) :=
  valid C N u ∧ (d ∈ u ∨ u ∈ A)

def part (C : Finset D) (d : D) (N : ℕ) (A : Finset (Finset D)) (u v : Finset D) :=
  ok C d N A u ∧ ok C d N A v ∧ (u ⊆ v ∨ v ⊆ u)

def Good (C : Finset D) (d : D) (N : ℕ) (A : Finset (Finset D)) :=
  ∀ x ∈ A, valid C N x ∧ d ∉ x ∧ ∀ y : Finset D, y.Nonempty → y ⊆ x → y ∈ A

variable [LinearOrder (Finset D)]

omit [LinearOrder (Finset D)] in
theorem full_ne (hc : C.Nonempty) (hN : 0 < N) : Nonempty (Realization (full C N)) := by
  obtain ⟨a,ha⟩ := hc
  have v : valid C N {a} := ⟨Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr ha,
    by rw [Finset.card_singleton]; omega⟩
  exact ⟨vertex {a} (show full C N {a} {a} from ⟨v,v,.inl (Finset.Subset.refl _)⟩)⟩

omit [LinearOrder (Finset D)] in
theorem part_symm (u v : Finset D) (h : part C d N A u v) : part C d N A v u :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

omit [LinearOrder (Finset D)] in
theorem link_top (hA : Good C d (m+2) A) (hx : x ∈ A) (hc : x.card = m+2) :
    link (part C d (m+2) A) x = full x (m+1) := by
  obtain ⟨vx,_,sx⟩ := hA x hx
  have ox : ok C d (m+2) A x := ⟨vx,.inr hx⟩
  have down (u : Finset D) (hne : u ≠ x) (hu : part C d (m+2) A u x) :
      valid x (m+1) u := by
    have hc' := hu.1.1.2.2
    have sub : u ⊆ x := hu.2.2.resolve_right (fun h =>
      hne (Finset.eq_of_subset_of_card_le h (hc ▸ hc' : u.card ≤ x.card)).symm)
    exact ⟨hu.1.1.1,sub,by
      by_contra! he
      exact hne (Finset.eq_of_subset_of_card_le sub (by omega))⟩
  have up (u : Finset D) (hu : valid x (m+1) u) :
      u ≠ x ∧ part C d (m+2) A u x := by
    have h := hu.2.2
    exact ⟨fun e => by subst u; omega,⟨⟨hu.1,Finset.Subset.trans hu.2.1 vx.2.1,by omega⟩,
      .inr (sx u hu.1 hu.2.1)⟩,ox,.inl hu.2.1⟩
  funext u v
  apply propext
  constructor
  · rintro ⟨h,hu,hv,hux,hvx⟩
    exact ⟨down u hu hux,down v hv hvx,h.2.2⟩
  · rintro ⟨hu,hv,h⟩
    obtain ⟨eu,pu⟩ := up u hu
    obtain ⟨ev,pv⟩ := up v hv
    exact ⟨⟨pu.1,pv.1,h⟩,eu,ev,pu,pv⟩

variable [LinearOrder D]

theorem link_small (hd : d ∈ C) (hA : Good C d (m+2) A) (hx : x ∈ A)
    (hm : ∀ y ∈ A, y.card ≤ x.card) (hc : x.card < m+2) :
    Nonempty (Realization (link (part C d (m+2) A) x)) ∧
      Fills m (univ : Set (Realization (link (part C d (m+2) A) x))) univ := by
  obtain ⟨vx,nx,_⟩ := hA x hx
  let p := insert d x
  have dp : d ∈ p := Finset.mem_insert_self _ _
  have op : ok C d (m+2) A p :=
    ⟨⟨⟨d,dp⟩,Finset.insert_subset hd vx.2.1,by
      rw [show p = insert d x from rfl,Finset.card_insert_of_notMem nx]
      omega⟩,.inl dp⟩
  have pn : p ≠ x := fun e => nx (e ▸ dp)
  have px : part C d (m+2) A p x := ⟨op,⟨vx,.inr hx⟩,.inr (Finset.subset_insert _ _)⟩
  have hp : link (part C d (m+2) A) x p p :=
    ⟨⟨op,op,.inl (Finset.Subset.refl _)⟩,pn,pn,px,px⟩
  refine ⟨⟨vertex p hp⟩,cone m p hp ?_⟩
  rintro y ⟨_,ny,_,hy,_⟩
  have yp : part C d (m+2) A y p := by
    refine ⟨hy.1,op,?_⟩
    rcases hy.2.2 with h|h
    · exact .inl (Finset.Subset.trans h (Finset.subset_insert _ _))
    · rcases hy.1.2 with he|he
      · exact .inr (Finset.insert_subset he h)
      · exact (ny (Finset.eq_of_subset_of_card_le h (hm y he)).symm).elim
  exact ⟨⟨yp,ny,pn,hy,px⟩,⟨part_symm _ _ yp,pn,ny,px,hy⟩⟩

theorem part_fills (hd : d ∈ C)
    (ind : ∀ B : Finset D, B.Nonempty → Fills m (univ : Set (Realization (full B (m+1)))) univ)
    (A : Finset (Finset D)) (hA : Good C d (m+2) A) :
    Fills (m+1) (univ : Set (Realization (part C d (m+2) A))) univ := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with he|hne
    · subst A
      have op : ok C d (m+2) ∅ {d} :=
        ⟨⟨Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr hd,by simp⟩,
          .inl (Finset.mem_singleton_self _)⟩
      apply cone _ {d} ⟨op,op,.inl (Finset.Subset.refl _)⟩
      intro y h
      have sy : ({d} : Finset D) ⊆ y :=
        Finset.singleton_subset_iff.mpr (h.1.2.resolve_right (Finset.notMem_empty _))
      exact ⟨⟨h.1,op,.inr sy⟩,⟨op,h.1,.inl sy⟩⟩
    obtain ⟨x,hx,hm⟩ := A.exists_max_image Finset.card hne
    have smaller : Good C d (m+2) (A.erase x) := by
      intro y hy
      obtain ⟨ny,ya⟩ := Finset.mem_erase.mp hy
      obtain ⟨vy,dy,sub⟩ := hA y ya
      refine ⟨vy,dy,fun z hz sz => Finset.mem_erase.mpr ⟨?_,sub z hz sz⟩⟩
      rintro rfl
      exact ny (Finset.eq_of_subset_of_card_le sz (hm y ya)).symm
    have fi := ih (A.erase x) (Finset.erase_ssubset hx) smaller
    have hlink : Nonempty (Realization (link (part C d (m+2) A) x)) ∧
        Fills m (univ : Set (Realization (link (part C d (m+2) A) x))) univ := by
      rcases (hA x hx).1.2.2.eq_or_lt with hc|hc
      · rw [link_top hA hx hc]
        exact ⟨full_ne (hA x hx).1.1 (by omega),ind x (hA x hx).1.1⟩
      · exact link_small hd hA hx hm hc
    apply add_vertex x part_symm hlink.1 hlink.2
    intro k hk f cf hf
    refine enlarge cf ?_ ?_ fi (Nat.lt_succ_of_le hk)
    · intro t u hu v hv
      have h := pair_of_mem _ hu hv
      have sub (y : Finset D) (hy : y ∈ supp (f t)) (oy : ok C d (m+2) A y) :
          ok C d (m+2) (A.erase x) y :=
        ⟨oy.1,oy.2.imp_right fun a => Finset.mem_erase.mpr ⟨fun e => hf t (e ▸ hy),a⟩⟩
      exact ⟨sub u hu h.1,sub v hv h.2.1,h.2.2⟩
    · intro u v h
      exact ⟨⟨h.1.1,h.1.2.imp_right (fun a => Finset.erase_subset _ _ a)⟩,
        ⟨h.2.1.1,h.2.1.2.imp_right (fun a => Finset.erase_subset _ _ a)⟩,h.2.2⟩

theorem finite_fills (m : ℕ) (C : Finset D) (hc : C.Nonempty) :
    Fills m (univ : Set (Realization (full C (m+1)))) univ := by
  induction m generalizing C with
  | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
  | succ m ih =>
    obtain ⟨d,hd⟩ := hc
    let A := C.powerset.filter fun x => x.Nonempty ∧ x.card ≤ m+2 ∧ d ∉ x
    have hA : Good C d (m+2) A := by
      intro x hx
      obtain ⟨h,hx,hc,hne⟩ := Finset.mem_filter.mp hx
      have sub := Finset.mem_powerset.mp h
      exact ⟨⟨hx,sub,hc⟩,hne,fun y hy sy => Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.Subset.trans sy sub),hy,
          (Finset.card_le_card sy).trans hc,fun he => hne (sy he)⟩⟩
    have eq : part C d (m+2) A = full C (m+2) := by
      have h (x) : ok C d (m+2) A x ↔ valid C (m+2) x := by
        refine ⟨And.left,fun h => ⟨h,or_iff_not_imp_left.mpr fun nd => ?_⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.2.1,h.1,h.2.2,nd⟩
      funext u v
      simp only [part,full,h]
    rw [← eq]
    exact part_fills hd ih A hA

end Simplex

/-- The order complex of the nonempty faces of cardinality at most m is
(m−2)-connected. Any compact sphere lands in a finite family of faces. -/
theorem simplex_fills {D : Type} [LinearOrder D] [Nonempty D] {m : ℕ} (hm : 0 < m) :
    Fills (m-1) (univ : Set (Realization (simplexRel D m))) univ := by
  classical
  let : LinearOrder (Finset D) := linearOrderOfSTO WellOrderingRel
  cases m with
  | zero => omega
  | succ m =>
    intro k hk f cf _
    obtain ⟨A,hA⟩ := compact_support (isCompact_range cf)
    let d := Classical.arbitrary D
    let C := insert d (A.biUnion id)
    have fc := Simplex.finite_fills m C ⟨d,Finset.mem_insert_self _ _⟩
    have sub (t) (u : Finset D) (hu : u ∈ supp (f t)) : u ⊆ C := by
      intro a ha
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨u,hA _ (mem_range_self t) hu,ha⟩)
    have h (t) (u) (hu : u ∈ supp (f t)) (v) (hv : v ∈ supp (f t)) :
        Simplex.full C (m+1) u v := by
      obtain ⟨nu,nv,cu,cv,c⟩ := pair_of_mem _ hu hv
      exact ⟨⟨nu,sub t u hu,cu⟩,⟨nv,sub t v hv,cv⟩,c⟩
    have inc (u v) (h : Simplex.full C (m+1) u v) : simplexRel D (m+1) u v :=
      ⟨h.1.1,h.2.1.1,h.1.2.2,h.2.1.2.2,h.2.2⟩
    obtain ⟨y,H,cH,h0,h1⟩ := Simplex.enlarge cf h inc fc hk
    exact ⟨y,H,cH,h0,h1,fun _ => mem_univ _⟩

end
end Schesler.FlagSpace
