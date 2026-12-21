/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import BrownMatchingBase
public import BrownDelete

@[expose] public section


open Function Topology Set
namespace Schesler
namespace FlagSpace
noncomputable section

/-- Change the vertices in order of rank. Two successive maps are contiguous
because every changed vertex is adjacent to all unchanged vertices in the
same simplex. The support of the final map lies in the requested image. -/
theorem rank_homotopy {V X : Type} [LinearOrder V] [TopologicalSpace X] [CompactSpace X]
    {R : V → V → Prop} (hs : ∀ x y, R x y → R y x) (P : V → Prop)
    (r : V → ℕ) (N : ℕ) (φ : V → V)
    (hφ : ∀ x y, P x → P y → R x y → R (φ x) (φ y))
    (hc : ∀ x y, P x → P y → R x y → r x ≤ r y → R (φ x) y)
    {f : X → Realization R} (cf : Continuous f)
    (hf : ∀ t, ∀ x ∈ supp (f t), P x ∧ r x < N) :
    ∃ H : unitInterval × X → Realization R, Continuous H ∧
      (∀ t, H (0,t) = f t) ∧ ∀ t, supp (H (1,t)) ⊆ (supp (f t)).image φ := by
  let T (x y : V) := R x y ∧ P x ∧ P y
  have ht (t) : ∀ x ∈ supp (f t), ∀ y ∈ supp (f t), T x y :=
    fun x hx y hy => ⟨pair_of_mem _ hx hy,(hf _ _ hx).1,(hf _ _ hy).1⟩
  let F (t : X) := recast T (f t) (ht t)
  have cF : Continuous F := continuous_recast T cf ht
  let p (k : ℕ) (x : V) := if r x < k then φ x else x
  have adj (k l : ℕ) (hkl : k ≤ l+1) (hlk : l ≤ k+1) (x y) (h : T x y) :
      R (p k x) (p l y) := by
    unfold p
    split <;> split
    · exact hφ x y h.2.1 h.2.2 h.1
    · exact hc x y h.2.1 h.2.2 h.1 (by omega)
    · exact hs _ _ (hc y x h.2.2 h.2.1 (hs _ _ h.1) (by omega))
    · exact h.1
  let G (k : ℕ) := relabel (p k) (adj k k (Nat.le_succ k) (Nat.le_succ k)) ∘ F
  have cG (k : ℕ) : Continuous (G k) := (relabel_continuous _ _).comp cF
  have sG (k t) : supp (G k t) ⊆ (supp (f t)).image (p k) := by
    have h := supp_relabel (p k) (adj k k (Nat.le_succ k) (Nat.le_succ k)) (F t)
    unfold F at h
    rwa [supp_recast] at h
  have step (k : ℕ) (t) (x) (hx : x ∈ supp (G k t) ∪ supp (G (k+1) t)) :
      ∃ i, k ≤ i ∧ i ≤ k+1 ∧ ∃ u ∈ supp (f t), p i u = x := by
    rcases Finset.mem_union.mp hx with h|h
    · exact ⟨k,le_rfl,Nat.le_succ _,Finset.mem_image.mp (sG _ _ h)⟩
    exact ⟨k+1,Nat.le_succ _,le_rfl,Finset.mem_image.mp (sG _ _ h)⟩
  have hom (k : ℕ) : ∃ H : unitInterval × X → Realization R,
      Continuous H ∧ (∀ t, H (0,t) = f t) ∧ ∀ t, H (1,t) = G k t := by
    induction k with
    | zero =>
      refine ⟨_,cf.comp continuous_snd,fun _ => rfl,fun t => ?_⟩
      apply ext
      intro u
      change (f t).eval u = (f t).eval (u ∘ p 0)
      simp [p,Function.comp_def]
    | succ k ih =>
      obtain ⟨H,cH,h0,h1⟩ := ih
      obtain ⟨J,cJ,j0,j1,_⟩ := blend (cG k) (cG (k+1)) (by
        intro t x hx y hy
        obtain ⟨i,hi,hi',u,hu,rfl⟩ := step k t x hx
        obtain ⟨l,hl,hl',v,hv,rfl⟩ := step k t y hy
        exact adj i l (by omega) (by omega) _ _ (ht _ _ hu _ hv))
      obtain ⟨U,cU,u0,u1,_⟩ := join_controlled (h:=fun _ => 0) (u:=0) H J cH cJ
        (fun t => (h1 t).trans (j0 t).symm) (fun _ => le_rfl) (fun _ => le_rfl)
      exact ⟨U,cU,fun t => (u0 t).trans (h0 t),fun t => (u1 t).trans (j1 t)⟩
  obtain ⟨H,cH,h0,h1⟩ := hom N
  refine ⟨H,cH,h0,fun t => ?_⟩
  rw [h1]
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (sG _ _ hx)
  exact Finset.mem_image.mpr ⟨u,hu,(ite_eq_left (hf _ _ hu).2).symm⟩

end
end FlagSpace

namespace DyadicAction.Forest.Stein
noncomputable section
open FlagSpace

variable {n m : ℕ} {x y : Finset ℕ}

theorem matching_symm (n : ℕ) (x y : Finset ℕ) (h : Matching n x y) :
    Matching n y x := ⟨h.2.1,h.1,h.2.2.symm⟩

private theorem compare_size (h : Matching n x y) (k : x.card ≤ y.card) : x ⊆ y := by
  rcases h.2.2 with s|s
  · exact s
  exact (Finset.eq_of_subset_of_card_le s k).symm.subset

private theorem size_bound (h : Good n x) : x.card ≤ n :=
  (Finset.card_le_card (show x ⊆ Finset.range n from fun i hi =>
    Finset.mem_range.mpr (h.2.1 i hi))).trans (Finset.card_range _).le

private theorem erase_good (h : Good n x) (hx : x ≠ {1}) : Good n (x.erase 1) := by
  refine ⟨Finset.ne_empty_iff_nonempty.mp (fun he =>
    ((Finset.erase_eq_empty_iff x 1).mp he).elim h.1.ne_empty hx),?_,?_⟩
  · exact fun i hi => h.2.1 i (Finset.mem_erase.mp hi).2
  exact fun i hi hu => h.2.2 i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hu).2

private theorem insert_good (hn : 0 < n) (h : Good n x) (hx : 1 ∉ x) :
    Good n (insert 0 x) := by
  refine ⟨Finset.insert_nonempty _ _,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hn
    exact h.2.1 _ hi
  intro i hi hu
  have hu' : i+1 ∈ x := (Finset.mem_insert.mp hu).resolve_left (Nat.succ_ne_zero _)
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact hx hu'
  exact h.2.2 _ hi hu'

private theorem singletonGood (hn : 0 < n) : Good n {0} := by
  simp [Good,hn]

open Classical in
local instance : LinearOrder (Finset ℕ) :=
  linearOrderOfSTO WellOrderingRel
local instance (priority := high) : DecidableEq (Finset ℕ) := LinearOrder.toDecidableEq

/-- Away from the singleton {1}, erase the edge 1 in increasing order
of cardinality. Insert 0 in decreasing order and cone to {0}. -/
private theorem matching_away (hn : 0 < n) {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → Realization (Matching n)} (cf : Continuous f)
    (hf : ∀ t, {1} ∉ supp (f t)) :
    ∃ y : Realization (Matching n), ∃ H : unitInterval × X → Realization (Matching n),
      Continuous H ∧ (∀ t, H (0,t) = f t) ∧ ∀ t, H (1,t) = y := by
  have e (x y : Finset ℕ) (h : x ⊆ y) : x.erase 1 ⊆ y.erase 1 := by
    intro a ha
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_erase.mpr ⟨ne,h mem⟩
  obtain ⟨H,cH,h0,h1⟩ := rank_homotopy (matching_symm n) (fun x => x ≠ {1})
    Finset.card (n+1) (fun x => x.erase 1)
    (fun x y hx hy h => ⟨erase_good h.1 hx,erase_good h.2.1 hy,
      h.2.2.imp (e x y) (e y x)⟩)
    (fun x y hx _ h le => ⟨erase_good h.1 hx,h.2.1,
      .inl ((Finset.erase_subset _ _).trans (compare_size h le))⟩)
    cf (fun t x hx => ⟨fun eq => hf t (eq ▸ hx),
      Nat.lt_succ_of_le (size_bound (pair_of_mem _ hx hx).1)⟩)
  let g (t) := H (1,t)
  have cg : Continuous g := cH.comp (continuous_const.prodMk continuous_id)
  have good (t) (x) (hx : x ∈ supp (g t)) : 1 ∉ x ∧ n - x.card < n+1 := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (h1 t hx)
    exact ⟨Finset.notMem_erase _ _,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  obtain ⟨J,cJ,j0,j1⟩ := rank_homotopy (matching_symm n) (fun x => 1 ∉ x)
    (fun x => n - x.card) (n+1) (insert 0)
    (fun x y hx hy h => ⟨insert_good hn h.1 hx,insert_good hn h.2.1 hy,
      h.2.2.imp (Finset.insert_subset_insert _) (Finset.insert_subset_insert _)⟩)
    (fun x y hx _ h le => by
      have b := size_bound h.2.1
      exact ⟨insert_good hn h.1 hx,h.2.1,.inr ((compare_size (matching_symm n x y h)
        (by omega)).trans (Finset.subset_insert _ _))⟩)
    cg good
  have vgood : Matching n {0} {0} := ⟨singletonGood hn,singletonGood hn,.inl (by rfl)⟩
  let v := vertex {0} vgood
  let b t := J (1,t)
  have cb : Continuous b := cJ.comp (continuous_const.prodMk continuous_id)
  have adj (t) (x) (hx : x ∈ supp (b t)) : Matching n {0} x := by
    refine ⟨singletonGood hn,(pair_of_mem _ hx hx).1,.inl ?_⟩
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (j1 t hx)
    exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have hv {x} (h : x ∈ supp v) : x = {0} := vertex_support _ _ h
  obtain ⟨K,cK,k0,k1,_⟩ := blend cb (continuous_const (y:=v)) (by
    intro t x hx y hy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact pair_of_mem _ hx hy
    · rw [hv hy]
      exact matching_symm _ _ _ (adj t x hx)
    · rw [hv hx]
      exact adj t y hy
    · rw [hv hx,hv hy]
      exact vgood)
  obtain ⟨U,cU,u0,u1,_⟩ := join_controlled (h:=fun _ => 0) (u:=0) H J cH cJ
    (fun t => (j0 t).symm) (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨W,cW,w0,w1,_⟩ := join_controlled (h:=fun _ => 0) (u:=0) U K cU cK
    (fun t => (u1 t).trans (k0 t).symm) (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨v,W,cW,fun t => (w0 t).trans ((u0 t).trans (h0 t)),fun t => (w1 t).trans (k1 t)⟩

private def down (x : Finset ℕ) := (x.erase 1).image (· - 3)
private def up (x : Finset ℕ) := insert 1 (x.image (· + 3))

private theorem down_mono (h : x ⊆ y) : down x ⊆ down y :=
  Finset.image_subset_image fun _ hi => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hi).1,h (Finset.mem_erase.mp hi).2⟩

private theorem up_mono (h : x ⊆ y) : up x ⊆ up y :=
  Finset.insert_subset_insert _ (Finset.image_subset_image h)

private theorem one_mem (h : Matching n x {1}) : 1 ∈ x := by
  rcases h.2.2 with he|he
  · have e := (Finset.subset_singleton_iff.mp he).resolve_left h.1.1.ne_empty
    rw [e]
    exact Finset.mem_singleton_self _
  exact he (Finset.mem_singleton_self _)

private theorem large (h : Matching n x {1}) {i : ℕ} (hi : i ∈ x.erase 1) : 3 ≤ i := by
  obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
  have h₀ : i ≠ 0 := fun e => h.1.2.2 0 (e ▸ hi) (one_mem h)
  have h₂ : i ≠ 2 := fun e => h.1.2.2 1 (one_mem h) (show 2 ∈ x from e ▸ hi)
  omega

private theorem down_good (h : Matching n x {1}) (e : x ≠ {1}) : Good (n-3) (down x) := by
  refine ⟨(erase_good h.1 e).1.image _,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    have := large h ha
    have := h.1.2.1 a (Finset.mem_erase.mp ha).2
    omega
  intro i hi hj
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hj
  have ha' := large h ha
  have hb' := large h hb
  have eq : b = a+1 := by omega
  exact h.1.2.2 a (Finset.mem_erase.mp ha).2 (eq ▸ (Finset.mem_erase.mp hb).2)

private theorem up_good (hn : 3 ≤ n) (h : Good (n-3) x) : Good n (up x) := by
  refine ⟨Finset.insert_nonempty _ _,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h'
    · omega
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h'
    have := h.2.1 a ha
    omega
  intro i hi hj
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rcases Finset.mem_insert.mp hj with h'|h'
    · omega
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp h'
    omega
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_insert.mp hj with h'|h'
  · omega
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h'
  exact h.2.2 _ ha ((show b = a+1 by omega) ▸ hb)

private theorem up_big (h : Good (n-3) x) : up x ≠ {1} := by
  obtain ⟨i,hi⟩ := h.1
  have h' : i+3 ∈ up x :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
  intro e
  rw [e,Finset.mem_singleton] at h'
  omega

private theorem up_down (h : Matching n x {1}) : up (down x) = x := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact one_mem h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    rw [Nat.sub_add_cancel (large h ha)]
    exact (Finset.mem_erase.mp ha).2
  intro hi
  by_cases e : i = 1
  · exact Finset.mem_insert.mpr (Or.inl e)
  have he := Finset.mem_erase.mpr ⟨e,hi⟩
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
    ⟨i-3,Finset.mem_image.mpr ⟨i,he,rfl⟩,Nat.sub_add_cancel (large h he)⟩))

private theorem up_link (hn : 3 ≤ n) (h : Matching (n-3) x y) :
    link (Matching n) {1} (up x) (up y) := by
  have aux (z) (hz : Good (n-3) z) : Matching n (up z) {1} :=
    ⟨up_good hn hz,by simp [Good,show 1 < n by omega],
      .inr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))⟩
  exact ⟨⟨up_good hn h.1,up_good hn h.2.1,h.2.2.imp up_mono up_mono⟩,
    up_big h.1,up_big h.2.1,aux _ h.1,aux _ h.2.1⟩

/-- Connectivity of the matching complex of an n-edge path, realized
as the order complex of its nonempty matchings. -/
theorem matching_fills (h : 3*m+1 ≤ n) :
    Fills m (univ : Set (Realization (Matching n))) univ := by
  induction m generalizing n with
  | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
  | succ m ih =>
    have hn : 3 ≤ n := by omega
    have g := singletonGood (n := n-3) (by omega)
    have hl := up_link hn (show Matching (n-3) {0} {0} from ⟨g,g,.inl (by rfl)⟩)
    refine add_vertex {1} (matching_symm n) ⟨vertex _ hl⟩ ?_
      (fun _ _ _ cf hf => matching_away (by omega) cf hf)
    refine fills_retract down up ?_ (fun _ _ => up_link hn)
      (fun x hx => up_down hx.2.2.2.1) (ih (n:=n-3) (by omega))
    rintro x y ⟨hxy,hx,hy,hx',hy'⟩
    exact ⟨down_good hx' hx,down_good hy' hy,hxy.2.2.imp down_mono down_mono⟩

end
end DyadicAction.Forest.Stein
end Schesler
