/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsDefs

@[expose] public section


namespace Schesler.Rips
noncomputable section

variable {X Y Z R : Type} [CommRing R]

theorem chain_induction {P : Chain X R → Prop} (c : Chain X R)
    (hz : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (hs : ∀ (r : R) a, P a → P (r • a)) (hu : ∀ l ∈ c.support, P (unit l)) : P c := by
  have h := Finset.sum_induction (s:=c.support) (fun l => Finsupp.single l (c l)) P ha hz
    (fun l hl => (Finsupp.smul_single_one l (c l)) ▸ show P (c l • Finsupp.single l 1) from
      hs _ _ (hu l hl))
  exact (Finsupp.sum_single c) ▸ (show P (c.sum Finsupp.single) from h)

theorem chain_ext {N : Type} [AddCommMonoid N] [Module R N]
    {f g : Chain X R →ₗ[R] N} (h : ∀ l, f (unit l) = g (unit l)) : f = g := by
  apply Finsupp.lhom_ext
  intro l r
  rw [← Finsupp.smul_single_one,map_smul,map_smul]
  exact congrArg (r • ·) (h l)

@[simp] theorem d_unit (l : List X) : d (unit l : Chain X R) = bd l := by
  rw [d,unit,Finsupp.linearCombination_single,one_smul]

@[simp] theorem cone_unit (x : X) (l : List X) :
    cone x (unit l : Chain X R) = unit (x::l) := by
  rw [cone,unit,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single];rfl

@[simp] theorem push_unit (f : X → Y) (l : List X) :
    push f (unit l : Chain X R) = unit (l.map f) := by
  rw [push,unit,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single];rfl

@[simp] theorem d_cone (x : X) (c : Chain X R) : d (cone x c) = c - cone x (d c) := by
  have h : d.comp (cone x) = (LinearMap.id : Chain X R →ₗ[R] _) - (cone x).comp d := by
    apply chain_ext
    intro l
    simp [bd]
  exact DFunLike.congr_fun h c

@[simp] theorem d_bd (l : List X) : d (bd l : Chain X R) = 0 := by
  induction l with
  | nil => simp [bd]
  | cons x l ih => rw [bd,map_sub,d_unit,d_cone,ih,map_zero,sub_zero,sub_self]

@[simp] theorem d_d (c : Chain X R) : d (d c) = 0 := by
  have h : d.comp d = (0 : Chain X R →ₗ[R] _) := by
    apply chain_ext
    intro l
    simp
  exact DFunLike.congr_fun h c

theorem push_comp (f : X → Y) (g : Y → Z) (c : Chain X R) :
    push g (push f c) = push (g ∘ f) c := by
  have h : (push g).comp (push f) = (push (g ∘ f) : Chain X R →ₗ[R] _) := by
    apply chain_ext
    intro l
    simp
  exact DFunLike.congr_fun h c

@[simp] theorem push_id (c : Chain X R) : push id c = c := by
  have h : push id = (LinearMap.id : Chain X R →ₗ[R] _) := by
    apply chain_ext
    intro l
    simp
  exact DFunLike.congr_fun h c

theorem push_cone (f : X → Y) (x : X) (c : Chain X R) :
    push f (cone x c) = cone (f x) (push f c) := by
  have h : (push f).comp (cone x) =
      ((cone (f x)).comp (push f) : Chain X R →ₗ[R] _) := by
    apply chain_ext
    intro l
    simp
  exact DFunLike.congr_fun h c

theorem push_bd (f : X → Y) (l : List X) : push f (bd l : Chain X R) = bd (l.map f) := by
  induction l with
  | nil => simp [bd]
  | cons x l ih => rw [bd,map_sub,push_unit,push_cone,ih,List.map_cons,bd]

theorem d_push (f : X → Y) (c : Chain X R) : d (push f c) = push f (d c) := by
  have h : d.comp (push f) = ((push f).comp d : Chain X R →ₗ[R] _) := by
    apply chain_ext
    intro l
    simp [push_bd]
  exact DFunLike.congr_fun h c

namespace Holds
variable {P : List X → Prop} {Q : List Y → Prop} {a b : Chain X R} {l : List X}

theorem zero (P : List X → Prop) : Holds P (0 : Chain X R) := by simp [Holds]

theorem unit (h : P l) : Holds P (Rips.unit l : Chain X R) := by
  intro t ht
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset ht)]

theorem mono {T : List X → Prop} (h : Holds P a) (hp : ∀ l, P l → T l) : Holds T a :=
  fun l hl => hp _ (h l hl)

theorem add (ha : Holds P a) (hb : Holds P b) : Holds P (a+b) := by
  classical
  intro l hl
  exact (Finset.mem_union.mp (Finsupp.support_add hl)).elim (ha l) (hb l)

theorem smul (ha : Holds P a) (r : R) : Holds P (r • a) :=
  fun l hl => ha l (Finsupp.support_smul hl)

theorem sub (ha : Holds P a) (hb : Holds P b) : Holds P (a-b) := by
  rw [sub_eq_add_neg,← neg_one_smul R b]
  exact ha.add (hb.smul _)

theorem map (h : Holds P a) (F : Chain X R →ₗ[R] Chain Y R)
    (hf : ∀ l, P l → Holds Q (F (Rips.unit l))) : Holds Q (F a) := by
  apply chain_induction (P:=fun c => Holds Q (F c)) a
  · rw [map_zero]; exact zero _
  · intro a b ha hb;rw [map_add];exact ha.add hb
  · intro r a ha;rw [map_smul];exact ha.smul _
  exact fun l hl => hf l (h l hl)

theorem cone {T : List X → Prop} (h : Holds P a) (x : X)
    (hp : ∀ l, P l → T (x::l)) : Holds T (Rips.cone x a) := by
  refine h.map (Rips.cone x) ?_
  intro l hl
  rw [cone_unit]
  exact unit (hp _ hl)

theorem push (h : Holds P a) (f : X → Y)
    (hp : ∀ l, P l → Q (l.map f)) : Holds Q (Rips.push f a) := by
  refine h.map (Rips.push f) ?_
  intro l hl
  rw [push_unit]
  exact unit (hp _ hl)

theorem bd (l : List X) :
    Holds (fun t => t.Sublist l ∧ t.length+1 = l.length) (Rips.bd l : Chain X R) := by
  induction l with
  | nil => rw [Rips.bd];exact zero _
  | cons x l ih =>
    rw [Rips.bd]
    exact (unit ⟨(List.Sublist.refl _).cons _,rfl⟩).sub
      (ih.cone x fun t ht => ⟨ht.1.cons_cons _,congrArg Nat.succ ht.2⟩)

theorem d {T : List X → Prop} (h : Holds P a)
    (hp : ∀ l, P l → ∀ t, t.Sublist l → t.length+1 = l.length → T t) :
    Holds T (Rips.d a) := by
  refine h.map Rips.d ?_
  intro l hl
  rw [d_unit]
  exact (bd l).mono fun t ht => hp l hl t ht.1 ht.2

end Holds

end
end Schesler.Rips
