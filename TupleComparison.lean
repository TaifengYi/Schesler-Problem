/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

import all SolutionCore
public import RipsBasic

/-!
# The two comparisons in Lemma 4

Chains use the augmented grading: a list of length n+1 is an n-simplex,
and the empty list is the generator in degree -1.  We build both chain
maps and their comparison homotopy together, one degree at a time.
-/

open Filter Function
namespace Schesler.TupleComparison
open Rips
open Resolution (Free Cover act kerAct finiteRes TypeFP act_single act_mul)
noncomputable section
variable {G K R I N : Type} [Monoid G] [Group K] [CommRing R]
  [AddCommGroup N] [Module R N] {n : ℕ} {ρ : G → N →ₗ[R] N}

abbrev Pure (n : ℕ) (c : Chain G R) := Holds (fun l => l.length = n) c

private theorem push_mul (a b : G) (c : Chain G R) :
    push (a * b * ·) c = push (a * ·) (push (b * ·) c) := by
  rw [push_comp]
  simp only [Function.comp_def,mul_assoc]

omit [Monoid G] in
private theorem pure_bd {l : List G} (hl : l.length = n+1) :
    Pure n (bd l : Chain G R) :=
  (Holds.bd l).mono fun _ ht => Nat.add_right_cancel (ht.2.trans hl)

omit [Monoid G] in
private theorem pure_d {c : Chain G R} (hc : Pure (n+1) c) : Pure n (d c) :=
  hc.d fun _ hl _ _ ht => Nat.add_right_cancel (ht.trans hl)

/-- At the entrance to degree n the previous syzygy maps to cycles
of length n via i.  We store the reverse map on boundaries as j = g∂,
so j∂ = 0.  Only i has to commute with the whole monoid. -/
private structure Stage (ι : K →* G) (ρ : G → N →ₗ[R] N) (n : ℕ) where
  i : N →ₗ[R] Chain G R
  j : Chain G R →ₗ[R] N
  h : Chain G R →ₗ[R] Chain G R
  size : ∀ x, Pure n (i x)
  closed : ∀ x, d (i x) = 0
  imul : ∀ a x, i (ρ a x) = push (a * ·) (i x)
  jmul : ∀ k x, j (push (ι k * ·) x) = ρ (ι k) (j x)
  hmul : ∀ k x, h (push (ι k * ·) x) = push (ι k * ·) (h x)
  hsize : ∀ c, Pure n c → Pure (n+1) (h c)
  jclosed : ∀ c, j (d c) = 0
  homotopy : ∀ c, Pure (n+1) c → d (h (d c)) = d c - i (j c)

variable {ι : K →* G}

private def initial (ι : K →* G) (R : Type) [CommRing R] :
    Stage ι (fun _ => (LinearMap.id : R →ₗ[R] R)) 0 where
  i := LinearMap.toSpanSingleton R _ (unit [])
  j := (Finsupp.linearCombination R (fun _ => (1 : R))).comp d
  h := 0
  size := fun x => (Holds.unit (P:= fun l : List G => l.length = 0) (l:=[]) rfl).smul x
  closed := by intro x; simp [LinearMap.toSpanSingleton_apply, bd]
  imul := by intro a x; simp [LinearMap.toSpanSingleton_apply]
  jmul := by
    intro k x
    let s : Chain G R →ₗ[R] R := Finsupp.linearCombination R fun _ => (1:R)
    have e : s.comp (push (ι k * ·)) = s := by
      apply chain_ext
      intro l
      rw [LinearMap.comp_apply,push_unit]
      simp [s,unit]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,d_push]
    exact DFunLike.congr_fun e (d x)
  hmul := by simp
  hsize := by intro c _; exact Holds.zero _
  jclosed := by simp
  homotopy := by
    intro c hc
    rw [LinearMap.zero_apply,map_zero,eq_comm,sub_eq_zero,LinearMap.comp_apply]
    apply chain_induction (P:=fun b : Chain G R =>
      b = (LinearMap.toSpanSingleton R _ (unit [] : Chain G R))
        ((Finsupp.linearCombination R (fun _ => (1:R))) b)) (d c)
    · simp
    · intro a b ha hb; rw [map_add,map_add,← ha,← hb]
    · intro r a ha; rw [map_smul,map_smul,← ha]
    intro l hl
    rw [List.length_eq_zero_iff.mp (pure_d hc l hl)]
    simp [LinearMap.toSpanSingleton_apply,unit]

namespace Stage
variable (S : Stage ι ρ n) (p : Cover ρ)

/-- The forward comparison on the current finite free module. Cone
the image of the boundary once per basis element, then translate. -/
private def forward (S : Stage ι ρ n) (p : Cover ρ) :
    Free G R p.rank →ₗ[R] Chain G R :=
  Finsupp.linearCombination R fun t : G × Fin p.rank =>
    push (t.1 * ·) (Rips.cone 1 (S.i (p.proj (Finsupp.single (1,t.2) 1))))

private theorem forward_mul (a : G) (x : Free G R p.rank) :
    S.forward p (act a x) = push (a * ·) (S.forward p x) := by
  suffices (S.forward p).comp (act a) = (push (a*·)).comp (S.forward p) from
    DFunLike.congr_fun this x
  apply Finsupp.lhom_ext
  rintro ⟨g,j⟩ b
  simp only [LinearMap.comp_apply,act_single,forward,Finsupp.linearCombination_single,
    map_smul,push_mul]

private theorem forward_bd (x : Free G R p.rank) :
    d (S.forward p x) = S.i (p.proj x) := by
  suffices d.comp (S.forward p) = S.i.comp p.proj from DFunLike.congr_fun this x
  apply Finsupp.lhom_ext
  rintro ⟨g,j⟩ b
  simp only [LinearMap.comp_apply,forward,Finsupp.linearCombination_single,map_smul,
    d_push,d_cone,S.closed,map_zero,sub_zero,← S.imul,← p.equiv,act_single,mul_one]
  rw [← map_smul,← map_smul,Finsupp.smul_single_one]

private theorem forward_size (x : Free G R p.rank) :
    Pure (n+1) (S.forward p x) := by
  induction x using Finsupp.induction with
  | zero => rw [map_zero]; exact Holds.zero _
  | single_add t b x _ _ ih =>
    rw [map_add]
    refine Holds.add ?_ ih
    rw [forward,Finsupp.linearCombination_single]
    apply Holds.smul
    refine Holds.push (P:= fun l => l.length = n+1) ?_ _ ?_
    · exact (S.size _).cone 1 fun l hl => by simp [hl]
    · intro l hl; simp [hl]

/-- Take a lift of j∂ on one tuple in each free K-orbit. The K-component of
the first entry specifies the translate needed to recover the given tuple. -/
private theorem reverse_exists (S : Stage ι ρ n) (p : Cover ρ)
    (a : G → K) (ha : ∀ k x, a (ι k * x) = k * a x) :
    ∃ g : Chain G R →ₗ[R] Free G R p.rank,
      (∀ c, p.proj (g c) = S.j c) ∧
      ∀ k c, g (push (ι k * ·) c) = act (ι k) (g c) := by
  choose v hv using fun l : List G => p.onto (S.j (unit l))
  let u : List G → Free G R p.rank
    | [] => 0
    | x :: xs => act (ι (a x)) (v ((x::xs).map (ι (a x)⁻¹ * ·)))
  let g := Finsupp.linearCombination R u
  have gu (l : List G) : g (unit l) = u l := by simp [g,unit]
  refine ⟨g,?_,?_⟩
  · suffices p.proj.comp g = S.j from fun c => DFunLike.congr_fun this c
    apply chain_ext
    intro l
    rw [LinearMap.comp_apply,gu]
    cases l with
    | nil =>
      have e := S.jclosed (unit [1])
      simpa [u,bd] using e.symm
    | cons x xs =>
      change p.proj (act (ι (a x)) (v ((x::xs).map (ι (a x)⁻¹ * ·)))) = _
      rw [p.equiv,hv,← S.jmul,push_unit,List.map_map]
      have e : (ι (a x) * ·) ∘ (ι (a x)⁻¹ * ·) = id := by
        funext z
        simp only [Function.comp_apply,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,id]
      rw [e,List.map_id]
  · intro k
    suffices g.comp (push (ι k * ·)) = (act (ι k)).comp g from fun c => DFunLike.congr_fun this c
    apply chain_ext
    intro l
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_unit,gu,gu]
    cases l with
    | nil => simp [u]
    | cons x xs =>
      have eq (y : G) : ι (a (ι k * x))⁻¹ * (ι k * y) = ι (a x)⁻¹ * y := by
        rw [ha,← mul_assoc,← map_mul, mul_inv_rev,inv_mul_cancel_right]
      simp only [List.map_cons,u,List.map_map,Function.comp_def,eq]
      rw [ha,map_mul,act_mul]

/-- A single degree of the two chain comparisons, and their homotopy. -/
private structure Step (S : Stage ι ρ n) (p : Cover ρ) where
  g : Chain G R →ₗ[R] Free G R p.rank
  g_bd : ∀ c, p.proj (g c) = S.j c
  g_mul : ∀ k c, g (push (ι k * ·) c) = act (ι k) (g c)
  H : Chain G R →ₗ[R] Chain G R
  H_mul : ∀ k c, H (push (ι k * ·) c) = push (ι k * ·) (H c)
  size : ∀ c, Pure (n+1) c → Pure (n+2) (H c)
  compare : ∀ c, Pure (n+1) c →
    d (H c) = c - S.forward p (g c) - S.h (d c)

private theorem step_exists (S : Stage ι ρ n) (p : Cover ρ)
    (a : G → K) (ha : ∀ k x, a (ι k * x) = k * a x) :
    Nonempty (Step S p) := by
  obtain ⟨g,hg,eg⟩ := S.reverse_exists p a ha
  let err : Chain G R →ₗ[R] Chain G R := LinearMap.id - (S.forward p).comp g - S.h.comp d
  have e (c : Chain G R) : err c = c - S.forward p (g c) - S.h (d c) := rfl
  have equiv (k : K) (c : Chain G R) :
      err (push (ι k * ·) c) = push (ι k * ·) (err c) := by
    rw [e,e,eg,S.forward_mul,d_push,S.hmul,map_sub,map_sub]
  have cycle (c : Chain G R) (hc : Pure (n+1) c) : d (err c) = 0 := by
    rw [e,map_sub,map_sub,S.forward_bd,hg,S.homotopy _ hc,sub_self]
  let u : List G → Chain G R
    | [] => 0
    | x::xs => Rips.cone x (err (unit (x::xs)))
  let H := Finsupp.linearCombination R u
  have hu (l : List G) : H (unit l) = u l := by simp [H,unit]
  refine ⟨⟨g,hg,eg,H,?_,?_,?_⟩⟩
  · intro k
    suffices H.comp (push (ι k * ·)) = (push (ι k * ·)).comp H from
      fun c => DFunLike.congr_fun this c
    apply chain_ext
    intro l
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_unit,hu,hu]
    cases l with
    | nil => simp [u]
    | cons x xs => simp only [List.map_cons,u,push_cone,← equiv,push_unit]
  · intro c hc
    refine Holds.map hc H ?_
    rintro (_|⟨x,xs⟩) hl
    · simp at hl
    have ht : Pure (n+1) (unit (x::xs) : Chain G R) := Holds.unit hl
    have he : Pure (n+1) (err (unit (x::xs))) := by
      rw [e]
      exact (ht.sub (S.forward_size p _)).sub (S.hsize _ (pure_d ht))
    rw [hu]
    exact he.cone x fun l hl => by simp [hl]
  · intro c hc
    rw [← e]
    apply chain_induction (P:=fun b => d (H b) = err b) c
    · simp
    · intro u v h h';rw [map_add,map_add,map_add,h,h']
    · intro r u h;rw [map_smul,map_smul,map_smul,h]
    intro l hl
    have ht := hc l hl
    rw [hu]
    cases l with
    | nil => simp at ht
    | cons x xs =>
      change d (Rips.cone x (err (unit (x::xs)))) = _
      rw [d_cone,cycle _ (Holds.unit ht),map_zero,sub_zero]

/-- Restrict f to the next syzygy, and send a tuple cycle back by g.
The next comparison only needs the homotopy identity on cycles. -/
private def advance (S : Stage ι ρ n) (p : Cover ρ) (t : Step S p) :
    Stage (R:=R) (N:=p.proj.ker) ι (kerAct p) (n+1) where
  i := (S.forward p).comp p.proj.ker.subtype
  j := (t.g.comp d).codRestrict p.proj.ker (by
    intro c
    rw [LinearMap.mem_ker,LinearMap.comp_apply,t.g_bd,S.jclosed])
  h := t.H
  size := fun x => S.forward_size p x.val
  closed := by
    intro x
    change d (S.forward p x.val) = 0
    rw [S.forward_bd,LinearMap.mem_ker.mp x.property,map_zero]
  imul := fun g x => S.forward_mul p g x.val
  jmul := by
    intro k x
    apply Subtype.ext
    change t.g (d (push (ι k * ·) x)) = act (ι k) (t.g (d x))
    rw [d_push,t.g_mul]
  hmul := t.H_mul
  hsize := t.size
  jclosed := by
    intro c
    apply Subtype.ext
    change t.g (d (d c)) = 0
    rw [d_d,map_zero]
  homotopy := by
    intro c hc
    change d (t.H (d c)) = d c - S.forward p (t.g (d c))
    rw [t.compare _ (pure_d hc),d_d,map_zero,sub_zero]

end Stage

/-- The comparison identity on tuples of length s+1. The forward map is
G-linear, whereas the reverse comparison and homotopies are only K-linear.
The rank is the number of tests before expanding their finite supports. -/
public structure Comparison (ι : K →* G) (R : Type) [CommRing R] (s : ℕ) where
  rank : ℕ
  f : Free G R rank →ₗ[R] Chain G R
  g : Chain G R →ₗ[R] Free G R rank
  H : Chain G R →ₗ[R] Chain G R
  h : Chain G R →ₗ[R] Chain G R
  f_mul : ∀ a x, f (act a x) = push (a * ·) (f x)
  g_mul : ∀ k c, g (push (ι k * ·) c) = act (ι k) (g c)
  H_mul : ∀ k c, H (push (ι k * ·) c) = push (ι k * ·) (H c)
  h_mul : ∀ k c, h (push (ι k * ·) c) = push (ι k * ·) (h c)
  f_size : ∀ x, Holds (fun l => l.length = s+1) (f x)
  H_size : ∀ c, Holds (fun l => l.length = s+1) c → Holds (fun l => l.length = s+2) (H c)
  h_size : ∀ c, Holds (fun l => l.length = s) c → Holds (fun l => l.length = s+1) (h c)
  identity : ∀ c, Holds (fun l => l.length = s+1) c → d (H c) = c - f (g c) - h (d c)

private theorem stages (a : G → K) (ha : ∀ k x, a (ι k * x) = k * a x)
    (s : ℕ) (S : Stage ι ρ n) (hf : finiteRes G R s N ρ) :
    Nonempty (Comparison ι R (n+s)) := by
  induction s generalizing n N with
  | zero =>
    obtain ⟨p⟩ := hf
    obtain ⟨t⟩ := S.step_exists p a ha
    exact ⟨⟨p.rank,S.forward p,t.g,t.H,S.h,S.forward_mul p,t.g_mul,t.H_mul,S.hmul,
      S.forward_size p,t.size,S.hsize,t.compare⟩⟩
  | succ s ih =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨t⟩ := S.step_exists p a ha
    rw [show n+s.succ = (n+1)+s by omega]
    exact ih (S.advance p t) hp

/-- Two comparisons through the last finite degree of a partial resolution. -/
public theorem comparison_maps (ι : K →* G) (a : G → K) (ha : ∀ k x, a (ι k * x) = k * a x)
    (hf : TypeFP G R n) : Nonempty (Comparison ι R n) := by
  simpa only [zero_add] using stages a ha n (initial ι R) hf

section Evaluate
omit [Monoid G]
private def ev (z : List G → R) : Chain G R →ₗ[R] R :=
  Finsupp.linearCombination R z

private theorem ev_unit (z : List G → R) (l : List G) : ev z (unit l) = z l := by
  simp [ev,unit]

private theorem eval_bd (z : Chain G R →ₗ[R] R) (l : List G) :
    z (bd l) = Bar.del (fun t => z (unit t)) l := by
  induction l generalizing z with
  | nil => simp [bd,Bar.del]
  | cons g l ih =>
    rw [bd,map_sub,Bar.del]
    have h := ih (z.comp (Rips.cone g))
    simpa only [LinearMap.comp_apply,cone_unit] using congrArg (z (unit l) - ·) h

private theorem pure_ext {y z : Chain G R →ₗ[R] R}
    (h : ∀ l : List G, l.length = n → y (unit l) = z (unit l))
    (c : Chain G R) (hc : Pure n c) : y c = z c := by
  apply chain_induction (P:=fun b => y b = z b) c
  · simp
  · intro a b ha hb;rw [map_add,map_add,ha,hb]
  · intro r a ha;rw [map_smul,map_smul,ha]
  intro l hl
  exact h _ (hc _ hl)

end Evaluate

/-- A fixed tuple list has finite support. Uniformity in the translating
element is preserved when we sum over this support. -/
private theorem on_chain {w : Filter I} (z : I → List G → R)
    (he : ∀ l : List G, l.length = n+1 → ∀ᶠ i in w, ∀ a : G, z i (l.map (a * ·)) = 0)
    (c : Chain G R) (hc : Pure (n+1) c) :
    ∀ᶠ i in w, ∀ a : G, ev (z i) (push (a * ·) c) = 0 := by
  apply chain_induction (P:=fun b =>
    ∀ᶠ i in w, ∀ a : G, ev (z i) (push (a * ·) b) = 0) c
  · exact Eventually.of_forall (by simp)
  · intro b b' hb hb'
    filter_upwards [hb,hb'] with i hi hi' a
    rw [map_add,map_add,hi,hi',add_zero]
  · intro r b hb
    filter_upwards [hb] with i hi a
    rw [map_smul,map_smul,hi,smul_zero]
  intro l hl
  filter_upwards [he _ (hc _ hl)] with i hi a
  rw [push_unit,ev_unit,hi]

private theorem on_free {w : Filter I} (T : Comparison ι R n) (z : I → List G → R)
    (he : ∀ l : List G, l.length = n+1 → ∀ᶠ i in w, ∀ a : G, z i (l.map (a * ·)) = 0) :
    ∀ᶠ i in w, ∀ x, ev (z i) (T.f x) = 0 := by
  have ht : ∀ᶠ i in w, ∀ j : Fin T.rank, ∀ a : G,
      ev (z i) (push (a * ·) (T.f (Finsupp.single (1,j) 1))) = 0 := by
    rw [eventually_all]
    exact fun j => on_chain z he _ (T.f_size _)
  filter_upwards [ht] with i hi
  suffices (ev (z i)).comp T.f = 0 from fun x => DFunLike.congr_fun this x
  apply Finsupp.lhom_ext
  rintro ⟨a,j⟩ r
  have h := hi j a
  rw [← T.f_mul,act_single,mul_one] at h
  rw [LinearMap.comp_apply,LinearMap.zero_apply,← Finsupp.smul_single_one,
      map_smul,map_smul,h,smul_zero]

/-- Eventual exactness from the two comparisons.  The last equality
in the proof is the evaluation of y (1 − fg) = y ∂ H + y h ∂.
The primitive is y h, the same cochain on every tuple. -/
public theorem eventually_exact {w : Filter I} (ι : K →* G) (a : G → K)
    (ha : ∀ k x, a (ι k * x) = k * a x) (hf : TypeFP G R n)
    (z : I → List G → R)
    (hi : ∀ i k (l : List G), l.length = n+1 → z i (l.map (ι k * ·)) = z i l)
    (hc : ∀ i (l : List G), l.length = n+2 → Bar.del (z i) l = 0)
    (he : ∀ l : List G, l.length = n+1 → ∀ᶠ i in w, ∀ g : G, z i (l.map (g * ·)) = 0) :
    ∀ᶠ i in w, ∃ b : List G → R,
      (∀ k (l : List G), l.length = n → b (l.map (ι k * ·)) = b l) ∧
      ∀ l : List G, l.length = n+1 → z i l = Bar.del b l := by
  obtain ⟨T⟩ := comparison_maps ι a ha hf
  filter_upwards [on_free T z he] with i kill
  have inv (k : K) (c : Chain G R) (h : Pure (n+1) c) :
      ev (z i) (push (ι k * ·) c) = ev (z i) c := by
    apply pure_ext (y:=(ev (z i)).comp (push (ι k * ·))) (z:=ev (z i)) _ c h
    intro l hl
    rw [LinearMap.comp_apply,push_unit,ev_unit,ev_unit,hi _ _ _ hl]
  have closed (c : Chain G R) (h : Pure (n+2) c) : ev (z i) (d c) = 0 := by
    apply pure_ext (y:=(ev (z i)).comp d) (z:=0) _ c h
    intro l hl
    rw [LinearMap.comp_apply,d_unit,eval_bd,LinearMap.zero_apply]
    simp only [ev_unit,hc i l hl]
  refine ⟨fun l => ev (z i) (T.h (unit l)),?_,?_⟩
  · intro k l hl
    dsimp only
    rw [← push_unit,T.h_mul]
    exact inv _ _ (T.h_size _ (Holds.unit hl))
  intro l hl
  have h := closed _ (T.H_size _ (Holds.unit hl))
  rw [T.identity _ (Holds.unit hl),map_sub,map_sub,kill,sub_zero,ev_unit,d_unit,sub_eq_zero] at h
  exact h.trans (eval_bd ((ev (z i)).comp T.h) l)

end
end Schesler.TupleComparison
