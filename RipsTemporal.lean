/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsMesh

@[expose] public section


open Set Topology
namespace Schesler.Rips
noncomputable section

variable {I M R : Type} [Fintype I] [CommRing R]

/-- For a sufficiently fine cycle, a controlled diagram ending at a
constant gives a controlled filling of the initial image of the cycle. -/
theorem temporal {A : Set (I → ℝ)} {E : M → M → Prop}
    {f : unitInterval × (I → ℝ) → M} {ε : ℝ} {b : M} (he : 0 < ε)
    (hb : ∀ x ∈ A, f (1,x) = b)
    (hf : ∀ x ∈ univ ×ˢ A, ∀ y ∈ univ ×ˢ A, dist x y < ε → E (f x) (f y))
    (hbb : E b b) {n : ℕ} {c : Chain (I → ℝ) R}
    (hc : Controlled (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y < ε) n c)
    (hd : d c = 0) :
    ∃ q : Chain M R, Controlled E (n+1) q ∧ d q = push (fun x => f (0,x)) c := by
  let F (s : unitInterval) (x : I → ℝ) := f (s,x)
  let P (s : unitInterval) := ∃ q : Chain M R, Controlled E (n+1) q ∧ d q = push (F s) c
  have p1 : P 1 := by
    refine ⟨cone b (push (F 1) c),?_,by rw [d_cone,d_push,hd,map_zero,map_zero,sub_zero]⟩
    have h : Holds (fun l => l.length = n ∧ ∀ x ∈ l, x = b) (push (F 1) c) := by
      refine Holds.push hc _ ?_
      intro l hl
      refine ⟨(List.length_map _).trans hl.1,?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact hb _ (hl.2 _ hy _ hy).1
    refine h.cone b ?_
    rintro l ⟨len,eq⟩
    refine ⟨congrArg Nat.succ len,?_⟩
    have e (x) (hx : x ∈ b::l) : x = b := (List.mem_cons.mp hx).elim id (eq _)
    intro x hx y hy
    rw [e x hx,e y hy]
    exact hbb
  have step (t) : ∀ᶠ u in 𝓝 t, P t ↔ P u := by
    refine Metric.eventually_nhds_iff.mpr ⟨ε,he,fun u hu => ?_⟩
    have cp : Controlled E (n+1) (prism (F t) (F u) c) := by
      refine prism_controlled _ _ (fun l hl => (hc l hl).1) ?_
      intro l hl x hx y hy z hz w hw
      obtain ⟨ax,ay,dxy⟩ := (hc l hl).2 x hx y hy
      have good (s v : unitInterval) (h : dist s v < ε) : E (F s x) (F v y) :=
        hf (s,x) ⟨mem_univ _,ax⟩ (v,y) ⟨mem_univ _,ay⟩ (by rw [Prod.dist_eq]; exact max_lt h dxy)
      rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
      · exact good t t (by rwa [dist_self])
      · exact good t u (by rwa [dist_comm])
      · exact good u t hu
      · exact good u u (by rwa [dist_self])
    have hp := d_prism (F t) (F u) c
    rw [hd,map_zero,add_zero] at hp
    constructor
    · rintro ⟨q,hq,dq⟩
      exact ⟨_,Holds.add cp hq,by rw [map_add,hp,dq,sub_add_cancel]⟩
    · rintro ⟨q,hq,dq⟩
      exact ⟨_,Holds.sub hq cp,by rw [map_sub,hp,dq,sub_sub_cancel]⟩
  have hp : IsClopen {t | P t} := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (step t).mono fun _ he => mt he.mpr ht
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (step t).mono fun _ he => he.mp ht
  exact (show (0 : unitInterval) ∈ {t | P t} by rw [hp.eq_univ ⟨1,p1⟩]; exact mem_univ _)

/-- It suffices to fill cycles indexed by a finite set. For each cycle
take only the vertices appearing in its finitely many supporting lists. -/
theorem criterion_of_finite {G R : Type} [Group G] [CommRing R] {M : Submonoid G} {m : ℕ}
    (h : ∀ n : ℕ, n ≤ m → ∀ S : Set G, S.Finite → ∃ T : Set G, T.Finite ∧
      ∀ (I : Type) [Fintype I] (a : I → M) (c : Chain I R),
        Controlled (fun i j => Bounded M S (a i) (a j)) n c → d c = 0 →
        ∃ q : Chain M R, Controlled (Bounded M T) (n+1) q ∧ d q = push a c) :
    Criterion M R m := by
  classical
  intro n hn S hs
  obtain ⟨T,ht,fill⟩ := h n hn S hs
  refine ⟨T,ht,fun c hc hd => ?_⟩
  let V : Finset M := insert 1 (c.support.biUnion List.toFinset)
  let a : V → M := Subtype.val
  let g (x : M) : V := if h : x ∈ V then ⟨x,h⟩ else ⟨1,Finset.mem_insert_self _ _⟩
  have left (l) (hl : l ∈ c.support) (x) (hx : x ∈ l) : a (g x) = x := by
    have h : x ∈ V := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨l,hl,List.mem_toFinset.mpr hx⟩)
    simp only [g,h,dite_true,a]
  have bound : Controlled (fun i j => Bounded M S (a i) (a j)) n (push g c) := by
    have holds : Holds (fun l => l ∈ c.support) c := fun _ h => h
    refine holds.push g ?_
    intro l hl
    refine ⟨(List.length_map _).trans (hc l hl).1,?_⟩
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    rw [left l hl x hx,left l hl y hy]
    exact (hc l hl).2 x hx y hy
  obtain ⟨q,hq,dq⟩ := fill V a _ bound (by rw [d_push,hd,map_zero])
  refine ⟨q,hq,dq.trans ?_⟩
  rw [push_comp]
  apply chain_induction (P := fun b => push (a ∘ g) b = b) c
  · rw [map_zero]
  · intro x y hx hy; rw [map_add,hx,hy]
  · intro r x hx; rw [map_smul,hx]
  · intro l hl
    rw [push_unit]
    exact congrArg unit (List.map_congr_left (left _ hl) |>.trans (List.map_id _))

end
end Schesler.Rips
