/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsSpace
public import BrownMatchingBase

@[expose] public section


open Finset Function Metric
namespace Schesler.Rips
noncomputable section
open scoped Classical
open FlagSpace

variable {G : Type} [Group G] {k n : ℕ}

/-- Greedy coloring in a well-order of the entire group. At most |S|
earlier neighbors can forbid a color at each step. -/
theorem coloring (S : Set G) (hs : S.Finite) :
    ∃ k, ∃ f : G → Colored G k, (∀ g, (f g).val = g) ∧
      ∀ x y, x⁻¹*y ∈ S → y⁻¹*x ∈ S → ColorRel S (f x) (f y) := by
  let N := hs.toFinset.card + 1
  let Prev (x : G) := (y : G) → WellOrderingRel y x → Fin N
  have pick (x : G) (p : Prev x) :
      ∃ c : Fin N, ∀ y, ∀ h : WellOrderingRel y x, x⁻¹*y ∈ S → c ≠ p y h := by
    let u (s : G) : Fin N := if h : WellOrderingRel (x*s) x then p (x*s) h else ⟨0,by unfold N;omega⟩
    have hn : ∃ c : Fin N, c ∉ hs.toFinset.image u := by
      by_contra! e
      have le := (card_le_card (show (univ : Finset (Fin N)) ⊆ hs.toFinset.image u from
        fun _ _ => e _)).trans card_image_le
      rw [card_univ,Fintype.card_fin] at le
      exact (Nat.not_succ_le_self _ le)
    obtain ⟨c,hc⟩ := hn
    refine ⟨c,fun y h hy he => hc (mem_image.mpr ⟨x⁻¹*y,hs.mem_toFinset.mpr hy,?_⟩)⟩
    simp [u,h,he]
  choose next hnext using pick
  have wf : WellFounded (WellOrderingRel : G → G → Prop) := WellOrderingRel.isWellOrder.wf
  let f := wf.fix (C:=fun _ => Fin N) next
  have hne (x y : G) (h : WellOrderingRel y x) (hy : x⁻¹*y ∈ S) : f x ≠ f y := by
    have e : f x = next x (fun y _ => f y) := WellFounded.fix_eq _ _ _
    rw [e]
    exact hnext x _ y h hy
  refine ⟨N,fun x => ⟨f x,x⟩,fun _ => rfl,fun x y hxy hyx => ?_⟩
  rcases trichotomous_of WellOrderingRel y x with h|h|h
  · exact .inr ⟨hne x y h hxy,hxy,hyx⟩
  · subst y; exact .inl rfl
  · exact .inr ⟨(hne y x h hyx).symm,hxy,hyx⟩

/-- Colors are primary. The global tie breaker never affects a simplex. -/
@[instance_reducible] def colorOrder (G : Type) (k : ℕ) : LinearOrder (Colored G k) :=
  let _ : LinearOrder G := linearOrderOfSTO WellOrderingRel
  LinearOrder.lift' (fun v : Colored G k => toLex (v.col,v.val)) (by
    rintro ⟨c,g⟩ ⟨d,h⟩ e
    have he : (c,g) = (d,h) := toLex.injective e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl)

attribute [local instance high] colorOrder

omit [Group G] in
theorem col_lt {v w : Colored G k} (h : v.col < w.col) : v < w := by
  let O : LinearOrder G := linearOrderOfSTO WellOrderingRel
  exact (@Prod.Lex.toLex_lt_toLex (Fin k) _ _ O.toLT (v.col,v.val) (w.col,w.val)).mpr (Or.inl h)

theorem translate_rel (S : Set G) (g : G) (v w : Colored G k) (h : ColorRel S v w) :
    ColorRel S (translate g v) (translate g w) := by
  rcases h with rfl|⟨hc,hu,hv⟩
  · exact .inl rfl
  exact .inr ⟨hc,by simpa [translate,mul_assoc] using hu,by simpa [translate,mul_assoc] using hv⟩

theorem strict_col {S : Set G} (s : FlagCell (ColorRel (k:=k) S) n) {i j} (h : i < j) :
    (s.val i).col < (s.val j).col := by
  have hl := s.val.strictMono h
  have hn := ((s.property i j).resolve_left hl.ne).1
  exact (lt_or_gt_of_ne hn).resolve_right (fun e => hl.not_gt (col_lt e))

def sendColor {S : Set G} (g : G) (s : FlagCell (ColorRel (k:=k) S) n) :
    FlagCell (ColorRel (k:=k) S) n :=
  ⟨OrderEmbedding.ofStrictMono (fun i => translate g (s.val i))
    (fun _ _ h => col_lt (strict_col s h)),fun i j => translate_rel S g _ _ (s.property i j)⟩

theorem support_ne {S : Set G} (x : Realization (ColorRel (G:=G) (k:=k) S)) : (supp x).Nonempty := by
  by_contra h
  have he := sum_supp x
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at he
  exact zero_ne_one he

/-- The colored complex admits the translation action with finitely many
orbits in each degree. A fixed point forces a fixed vertex because colors
are distinct throughout its support. -/
theorem color_action (S : Set G) (hs : S.Finite) :
    ∃ r : G → Realization (ColorRel (k:=k) S) → Realization (ColorRel (k:=k) S),
      FiniteCellAction G (complex (ColorRel (k:=k) S)) r ∧
      ∀ g x, supp (r g x) = (supp x).image (translate g) := by
  let Y := Realization (ColorRel (k:=k) S)
  let r (g : G) : Y → Y := relabel _ (translate_rel S g)
  have unit (x : Y) : r 1 x = x :=
    FlagSpace.ext fun f => congrArg x.eval (funext fun v =>
      congrArg f (show translate 1 v = v by simp [translate]))
  have mul (g h : G) (x : Y) : r (g*h) x = r g (r h x) :=
    FlagSpace.ext fun f => congrArg x.eval (funext fun v =>
      congrArg f (show translate (g*h) v = translate g (translate h v) by simp [translate,mul_assoc]))
  have push (g : G) (x : Y) : supp (r g x) = (supp x).image (translate g) := by
    apply Finset.Subset.antisymm (supp_relabel _ (translate_rel S g) x)
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have hm : u ∈ supp (r g⁻¹ (r g x)) := by rwa [←mul,inv_mul_cancel,unit]
    obtain ⟨v,hvtx,rfl⟩ := mem_image.mp (supp_relabel _ (translate_rel S g⁻¹) (r g x) hm)
    rw [show translate g (translate g⁻¹ v) = v by simp [translate]]
    exact hvtx
  refine ⟨r,⟨unit,mul,fun g => relabel_continuous _ (translate_rel S g),?_,?_,?_,?_⟩,push⟩
  · intro g x hx
    obtain ⟨u,hu⟩ := support_ne x
    have hv : translate g u ∈ supp x := by
      have hh : translate g u ∈ supp (r g x) := by rw [push]; exact mem_image_of_mem _ hu
      rwa [hx] at hh
    have he := coeff_pair x ((mem_supp _ _).mp hv) ((mem_supp _ _).mp hu)
    have eq := he.resolve_right (fun h => h.1 rfl)
    exact mul_right_cancel ((congrArg Colored.val eq).trans (one_mul u.val).symm)
  · intro K hK
    obtain ⟨C,hC⟩ := compact_support hK
    apply (Set.Finite.image2 (fun v u : Colored G k => v.val*u.val⁻¹)
      C.finite_toSet C.finite_toSet).subset
    rintro g ⟨x,hx,hgx⟩
    obtain ⟨u,hu⟩ := support_ne x
    have hv : translate g u ∈ supp (r g x) := by rw [push]; exact mem_image_of_mem _ hu
    exact ⟨_,hC _ hgx hv,_,hC _ hx hu,by simp [translate]⟩
  · intro g n s
    exact ⟨sendColor g s,transport_disk s (sendColor g s) (translate g) (r g)
      (fun _ _ => rfl) (fun _ => rfl)⟩
  · intro n
    let A := FlagCell (ColorRel (k:=k) S) n
    let D := Insert.insert (1:G) S
    let _ : Fintype ↥D := (hs.insert 1).fintype
    let base (s : A) := (s.val 0).val
    have hd (s : A) (i : Fin (n+1)) : (base s)⁻¹ * (s.val i).val ∈ D := by
      rcases s.property 0 i with he|he
      · exact Set.mem_insert_iff.mpr (.inl (by simp [base,he]))
      exact Set.mem_insert_iff.mpr (.inr he.2.1)
    let f (s : A) (i : Fin (n+1)) : Fin k × ↥D := ((s.val i).col,⟨_,hd s i⟩)
    let e := Fintype.equivFin (Fin (n+1) → Fin k × ↥D)
    refine ⟨_,fun s => e (f s),?_⟩
    intro s t he
    let g := base t * (base s)⁻¹
    refine ⟨g,transport_disk s t (translate g) (r g) (fun _ _ => rfl) ?_⟩
    intro i
    have hi := congrFun (e.injective he) i
    have hc : (s.val i).col = (t.val i).col := congrArg Prod.fst hi
    have hv : (base s)⁻¹ * (s.val i).val = (base t)⁻¹ * (t.val i).val :=
      congrArg (fun p : Fin k × ↥D => p.2.val) hi
    simp [translate,g,mul_assoc,hv,hc]

end
end Schesler.Rips
