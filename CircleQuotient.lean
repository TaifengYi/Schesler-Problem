/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution

@[expose] public section

/-!
# The dyadic circle quotient in Lemma 6

`Circle.T` acts on the line. Its image on dyadic circle points is the
circle group itself. Cutting at one fixed point removes the integer
translation ambiguity of a lift.
-/

namespace Schesler.Circle.Thompson
open Function DyadicAction
noncomputable section

/-- Reduction of a lift modulo integer translations. -/
def reduce : T →* Equiv.Perm CX where
  toFun := act
  map_one' := Equiv.ext act_one
  map_mul' g h := Equiv.ext (act_mul g h)

/-- Thompson's circle group, realized faithfully on the dyadic circle. -/
abbrev Base := reduce.range

def proj : T →* Base := reduce.rangeRestrict

theorem proj_surjective : Surjective proj := by
  rintro ⟨p, g, rfl⟩
  exact ⟨g,rfl⟩

def circle : PermLamps.Data Base CX where
  go g := g.val
  unit _ := rfl
  comp _ _ _ := rfl

theorem proj_apply (g : T) (x : CX) : circle.go (proj g) x = act g x := rfl

theorem tuple_orbits (n : ℕ) :
    Few (fun x y : Fin n → CX => ∃ g : Base, ∀ i, circle.go g (x i) = y i) := by
  obtain ⟨k,c,hc⟩ := circle_oligo n
  refine ⟨k,c,fun x y h => ?_⟩
  obtain ⟨g,hg⟩ := hc x y h
  exact ⟨proj g,hg⟩

/-- Choosing another deck translation has no effect on the circle map. -/
theorem same_reduction (r : CX) (n m : ℤ) (f : F) :
    proj (cutLift r n f) = proj (cutLift r m f) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change pt ((cutLift r n f).val x.val) = pt ((cutLift r m f).val x.val)
  rw [cutLift_apply,cutLift_apply,← add_assoc,← add_assoc,pt_add_int,pt_add_int]

/-- The restriction to the open chart recovers the interval map. -/
theorem recover_interval (r : CX) {n m : ℤ} {f g : F}
    (h : proj (cutLift r n f) = proj (cutLift r m g)) : f = g := by
  apply Subtype.ext
  apply OrderIso.ext
  funext x
  by_cases hx : x ≤ 0 ∨ 1 ≤ x
  · exact (f.property.2 x hx).trans (g.property.2 x hx).symm
  push Not at hx
  let y : Points := ⟨x,hx⟩
  have hh := congrArg (fun p : Base => circle.go p (point r y)) h
  rw [proj_apply, proj_apply, cutLift_point, cutLift_point] at hh
  exact congrArg Subtype.val (point_inj r hh)

/-- The deck subgroup consists of integer shifts of the line. -/
def deck : Multiplicative ℤ →* T :=
  MonoidHom.mk' (fun a => translate (a.toAdd : D)) (by
    intro a b
    apply t_ext
    intro x _ _
    change x + ((a.toAdd + b.toAdd : ℤ) : D) = x + b.toAdd + a.toAdd
    rw [Int.cast_add, add_comm (a.toAdd : D),add_assoc])

theorem deck_commute (n : Multiplicative ℤ) (g : T) : Commute (deck n) g :=
  t_ext (fun x _ _ => (t_int g x n.toAdd).symm)

theorem deck_injective : Injective deck := by
  intro n m h
  have e : (0 : D) + n.toAdd = 0 + m.toAdd :=
    congrArg (fun g : T => g.val 0) h
  exact Multiplicative.toAdd.injective (Int.cast_injective (add_left_cancel e))

theorem deck_mem (n : Multiplicative ℤ) : deck n ∈ proj.ker := by
  change proj (deck n) = 1
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change pt (x.val + n.toAdd) = x
  rw [pt_add_int,pt_val]

theorem cutLift_one (r : CX) (n : Multiplicative ℤ) :
    cutLift r n.toAdd 1 = deck n := by
  apply t_ext
  intro x _ _
  rw [cutLift_apply,map_one]
  change x - r.val + (r.val + n.toAdd) = x + n.toAdd
  rw [← add_assoc,sub_add_cancel]

theorem range_deck : deck.range = proj.ker := by
  apply SetLike.ext
  intro g
  constructor
  · rintro ⟨n,rfl⟩
    exact deck_mem n
  intro hg
  let r := pt 0
  have h : proj g = 1 := hg
  have hfix : act g r = r := congrArg (fun p : Base => circle.go p r) h
  obtain ⟨⟨n,f⟩,he⟩ := liftMarked_surjective r ∅ ⟨g,hfix,by simp⟩
  have eq : cutLift r n.toAdd f.val = g := congrArg Subtype.val he
  have hf : f.val = 1 := recover_interval r (n:=n.toAdd) (m:=n.toAdd) (by
    rw [eq,h,cutLift_one r n]
    exact (show proj (deck n) = 1 from deck_mem n).symm)
  exact ⟨n, (cutLift_one r n).symm.trans (hf ▸ eq)⟩

/-- The kernel of reduction is canonically infinite cyclic. -/
def deckEquiv : Multiplicative ℤ ≃* proj.ker :=
  MulEquiv.ofBijective (deck.codRestrict proj.ker deck_mem) (by
    constructor
    · exact fun _ _ h => deck_injective (congrArg Subtype.val h)
    · rintro ⟨g,hg⟩
      rw [←range_deck] at hg
      obtain ⟨n,rfl⟩ := hg
      exact ⟨n,rfl⟩)

theorem ker_central (g : T) (hg : g ∈ proj.ker) (t : T) : Commute g t := by
  rw [← range_deck] at hg
  obtain ⟨n,rfl⟩ := hg
  exact deck_commute n t

section Marked

variable {S : Finset CX} {r : CX} {s : Finset Points}

/-- The canonical lift fixing the chosen cut, followed by reduction. -/
def markReduction (hr : circleKeep S = cutKeep r s) :
    keep action s →* PermLamps.keep circle S :=
  MonoidHom.mk' (fun f => ⟨proj (cutLift r 0 f.val), by
    change cutLift r 0 f.val ∈ circleKeep S
    rw [hr]
    exact (liftMarked r s (1,f)).property⟩) (by
      intro f g
      apply Subtype.ext
      change proj (cutLift r 0 (f.val * g.val)) =
        proj (cutLift r 0 f.val) * proj (cutLift r 0 g.val)
      rw [←map_mul,←cutLift_mul,zero_add])

theorem markReduction_bijective (hr : circleKeep S = cutKeep r s) :
    Bijective (markReduction hr) := by
  constructor
  · intro f g h
    exact Subtype.ext (recover_interval r (n:=0) (m:=0) (congrArg Subtype.val h))
  rintro ⟨p,hp⟩
  obtain ⟨g,rfl⟩ := proj_surjective p
  change g ∈ circleKeep S at hp
  rw [hr] at hp
  obtain ⟨⟨n,f⟩,he⟩ := liftMarked_surjective r s ⟨g,hp⟩
  have eq : cutLift r n.toAdd f.val = g := congrArg Subtype.val he
  refine ⟨f,Subtype.ext ?_⟩
  exact (same_reduction r 0 n.toAdd f.val).trans (congrArg proj eq)

/-- A nonempty finite set of marks gives one interval group per gap,
with no integer translation factor left in the quotient. -/
theorem marked_equiv (S : Finset CX) (hS : S.Nonempty) :
    Nonempty (PermLamps.keep circle S ≃* (Fin S.card → F)) := by
  obtain ⟨r,hr⟩ := hS
  obtain ⟨s,he,hk⟩ := chart_marks S r hr
  rw [←hk]
  exact ⟨(MulEquiv.ofBijective (markReduction he) (markReduction_bijective he)).symm.trans
    (DyadicAction.stabilizer s)⟩

theorem marked_all (hb : BrownInput) (S : Finset CX) (hS : S.Nonempty) :
    AllF (PermLamps.keep circle S) := by
  obtain ⟨r,hr⟩ := hS
  obtain ⟨s,he,_⟩ := chart_marks S r hr
  let e := MulEquiv.ofBijective (markReduction he) (markReduction_bijective he)
  exact fun m => typeF_equiv e (DyadicAction.pointwise_all hb s m)

end Marked
end
end Schesler.Circle.Thompson
