/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsBasic

@[expose] public section


open Topology Set Filter

namespace Schesler.Rips
noncomputable section

section Prism
variable {X Y R : Type} [CommRing R] (f g : X → Y)

def prismAt : List X → Chain Y R
  | [] => 0
  | x :: l => cone (f x) (unit ((x::l).map g) - prismAt l)

def prism : Chain X R →ₗ[R] Chain Y R :=
  Finsupp.linearCombination R (prismAt f g)

theorem prism_unit (l : List X) :
    prism f g (unit l) = (prismAt f g l : Chain Y R) := by
  simp [prism,unit]

theorem prism_cone (x : X) (c : Chain X R) :
    prism f g (cone x c) = cone (f x) (cone (g x) (push g c) - prism f g c) := by
  induction c using chain_induction with
  | hz => simp
  | ha a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,map_add,add_sub_add_comm,map_add]
  | hs r a h => rw [map_smul,map_smul,h,map_smul,map_smul,map_smul,← smul_sub,map_smul]
  | hu l _ => rw [cone_unit,prism_unit,prismAt,push_unit,cone_unit,prism_unit,List.map_cons]

theorem d_prism (c : Chain X R) :
    d (prism f g c) + prism f g (d c) = push g c - push f c := by
  induction c using chain_induction with
  | hz => simp
  | ha a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb,add_sub_add_comm]
  | hs r a h => simp only [map_smul]; rw [← smul_add,h,smul_sub]
  | hu l hl =>
    clear hl
    induction l with
    | nil => simp [prism_unit,prismAt,bd]
    | cons x l ih =>
      rw [← cone_unit,prism_cone,d_cone,d_cone,map_sub (prism (R := R) f g),prism_cone,
        push_cone,push_cone,map_sub,d_cone,d_push]
      have e : push f (unit l : Chain X R) =
          push g (unit l) - (d (prism f g (unit l)) + prism f g (d (unit l))) := by
        rw [ih,sub_sub_cancel]
      rw [e]
      simp only [map_add,map_sub]
      abel

private theorem prismAt_support (l : List X) :
    Holds (fun t => t.length = l.length+1 ∧ ∀ z ∈ t, ∃ x ∈ l, z ∈ ({f x,g x} : Set Y))
      (prismAt f g l : Chain Y R) := by
  induction l with
  | nil => rw [prismAt]; exact Holds.zero _
  | cons x l ih =>
    rw [prismAt]
    let P (t : List Y) := t.length = (x::l).length ∧
      ∀ z ∈ t, ∃ y ∈ x::l, z ∈ ({f y,g y} : Set Y)
    have up : Holds P (unit ((x::l).map g) : Chain Y R) := by
      apply Holds.unit
      refine ⟨List.length_map _,fun z hz => ?_⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact ⟨y,hy,.inr rfl⟩
    have prev : Holds P (prismAt f g l : Chain Y R) := by
      refine ih.mono ?_
      rintro t ⟨len,h⟩
      refine ⟨len,fun z hz => ?_⟩
      obtain ⟨y,hy,eq⟩ := h z hz
      exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩
    refine (up.sub prev).cone _ ?_
    rintro t ⟨len,h⟩
    refine ⟨congrArg Nat.succ len,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨x,List.mem_cons_self,.inl rfl⟩
    · exact h z hz

/-- The chain homotopy of contiguous maps preserves the stated bound
on every pair of vertices of each prism simplex. -/
theorem prism_controlled {n : ℕ} {c : Chain X R} {E : Y → Y → Prop}
    (len : ∀ l ∈ c.support, l.length = n)
    (hc : ∀ l ∈ c.support, ∀ x ∈ l, ∀ y ∈ l,
      ∀ z ∈ ({f x,g x} : Set Y), ∀ w ∈ ({f y,g y} : Set Y), E z w) :
    Controlled E (n+1) (prism f g c) := by
  have holds : Holds (fun l => l ∈ c.support) c := fun _ h => h
  refine holds.map _ ?_
  intro l hl
  rw [prism_unit]
  refine (prismAt_support f g l).mono ?_
  rintro t ⟨length,h⟩
  refine ⟨length.trans (congrArg Nat.succ (len l hl)),?_⟩
  intro z hz w hw
  obtain ⟨x,hx,ez⟩ := h z hz
  obtain ⟨y,hy,ew⟩ := h w hw
  exact hc l hl x hx y hy z ez w ew

end Prism
variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CommRing R]

private theorem near {A : Set X} (ha : Convex ℝ A) {a : X} (ha' : a ∈ A)
    {ε : ℝ} {n : ℕ} {c : Chain X R}
    (hc : Controlled (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y < ε) n c)
    (t : unitInterval) :
    let F (s : unitInterval) (x : X) := (1-s.val) • a + s.val • x
    ∀ᶠ u in 𝓝 t, ∀ l ∈ c.support, ∀ x ∈ l, ∀ y ∈ l,
      ∀ z ∈ ({F t x, F u x} : Set X), ∀ w ∈ ({F t y, F u y} : Set X),
        z ∈ A ∧ w ∈ A ∧ dist z w < ε := by
  intro F
  have cnt (x : X) : Continuous fun t : unitInterval => F t x := by
    unfold F
    fun_prop
  have mem (s : unitInterval) (x : X) (hx : x ∈ A) : F s x ∈ A :=
    ha ha' hx (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)
  have reduced (s : unitInterval) (x y : X) (h : dist x y < ε) :
      dist (F s x) (F s y) < ε := by
    unfold F
    rw [dist_add_left]
    refine lt_of_le_of_lt ((dist_smul_pair s.val x y).trans ?_) h
    rw [dist_zero_right,Real.norm_of_nonneg s.property.1]
    exact mul_le_of_le_one_left dist_nonneg s.property.2
  apply (Finset.eventually_all _).mpr
  intro l hl
  apply (l.finite_toSet.eventually_all).mpr
  intro x hx
  apply (l.finite_toSet.eventually_all).mpr
  intro y hy
  obtain ⟨xa,ya,dxy⟩ := (hc l hl).2 x hx y hy
  have d := reduced t x y dxy
  have h1 : ∀ᶠ u in 𝓝 t, dist (F u x) (F t y) < ε :=
    ((cnt x).dist continuous_const).continuousAt.eventually_lt continuousAt_const d
  have h2 : ∀ᶠ u in 𝓝 t, dist (F t x) (F u y) < ε :=
    (continuous_const.dist (cnt y)).continuousAt.eventually_lt continuousAt_const d
  filter_upwards [h1,h2] with u hu hu'
  intro z hz w hw
  rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
  · exact ⟨mem _ _ xa,mem _ _ ya,d⟩
  · exact ⟨mem _ _ xa,mem _ _ ya,hu'⟩
  · exact ⟨mem _ _ xa,mem _ _ ya,hu⟩
  · exact ⟨mem _ _ xa,mem _ _ ya,reduced u x y dxy⟩

private theorem local_iff {P : unitInterval → Prop}
    (h : ∀ t, ∀ᶠ u in 𝓝 t, P t ↔ P u) (h0 : P 0) : P 1 := by
  have hp : IsClopen {t | P t} := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (h t).mono fun _ he => mt he.mpr ht
    · apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (h t).mono fun _ he => he.mp ht
  exact (show (1 : unitInterval) ∈ {t | P t} by rw [hp.eq_univ ⟨0,h0⟩]; exact mem_univ _)

/-- A cycle of lists of diameter strictly below ε fills with the same
strict mesh in a nonempty convex set. Along the affine contraction the
property of bounding is locally constant by the prism identity. -/
theorem mesh {A : Set X} (ha : Convex ℝ A) (hne : A.Nonempty)
    {ε : ℝ} (he : 0 < ε) {n : ℕ} {c : Chain X R}
    (hc : Controlled (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y < ε) n c)
    (hd : d c = 0) :
    ∃ b : Chain X R, Controlled (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y < ε) (n+1) b ∧ d b = c := by
  obtain ⟨a,ha'⟩ := hne
  let E (x y : X) := x ∈ A ∧ y ∈ A ∧ dist x y < ε
  let F (s : unitInterval) (x : X) := (1-s.val) • a + s.val • x
  let P (s : unitInterval) := ∃ b : Chain X R, Controlled E (n+1) b ∧ d b = push (F s) c
  have p0 : P 0 := by
    refine ⟨cone a (push (F 0) c),?_,by rw [d_cone,d_push,hd,map_zero,map_zero,sub_zero]⟩
    have h : Holds (fun l => l.length = n ∧ ∀ x ∈ l, x = a) (push (F 0) c) := by
      refine Holds.push hc _ ?_
      intro l hl
      refine ⟨(List.length_map _).trans hl.1,?_⟩
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      simp [F]
    refine h.cone a ?_
    rintro l ⟨len,eq⟩
    refine ⟨congrArg Nat.succ len,?_⟩
    have e (x) (hx : x ∈ a::l) : x = a := (List.mem_cons.mp hx).elim id (eq _)
    intro x hx y hy
    rw [e x hx,e y hy]
    exact ⟨ha',ha',by rwa [dist_self]⟩
  have step (t) : ∀ᶠ u in 𝓝 t, P t ↔ P u := by
    filter_upwards [near ha ha' hc t] with u hu
    have cp : Controlled E (n+1) (prism (F t) (F u) c) :=
      prism_controlled _ _ (fun l hl => (hc l hl).1) hu
    have hp := d_prism (F t) (F u) c
    rw [hd,map_zero,add_zero] at hp
    constructor
    · rintro ⟨b,hb,db⟩
      exact ⟨_,Holds.add cp hb,by rw [map_add,hp,db,sub_add_cancel]⟩
    · rintro ⟨b,hb,db⟩
      exact ⟨_,Holds.sub hb cp,by rw [map_sub,hp,db,sub_sub_cancel]⟩
  obtain ⟨b,hb,db⟩ := local_iff step p0
  have e : F 1 = id := by funext x; simp [F]
  rw [e,push_id] at db
  exact ⟨b,hb,db⟩

end
end Schesler.Rips
