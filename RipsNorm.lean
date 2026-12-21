/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsBasic

@[expose] public section


open Set Function
namespace Schesler.Rips
noncomputable section
open Resolution
open scoped Classical

variable {G : Type} [Group G] (M : Submonoid G)

/-- Choose a least entry in the preorder defined by the positive monoid,
resolving ties in favor of the first occurrence. -/
def anchor : List M → M
  | [] => 1
  | x::l => if l = [] ∨ x.val⁻¹ * (anchor l).val ∈ M then x else anchor l

theorem anchor_mem {l : List M} (h : l ≠ []) : anchor M l ∈ l := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x l ih =>
    rw [anchor]
    split
    · exact List.mem_cons_self
    next e => exact List.mem_cons_of_mem _ (ih (fun hn => e (.inl hn)))

theorem anchor_mul (g : M) {l : List M} (h : l ≠ []) :
    anchor M (l.map (g*·)) = g * anchor M l := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x l ih =>
    by_cases e : l = []
    · subst l;simp [anchor]
    rw [List.map_cons,anchor,ih e]
    conv_rhs => rw [anchor]
    have he (y : M) : (g*x).val⁻¹ * (g*y).val = x.val⁻¹ * y.val := by
      change (g.val*x.val)⁻¹ * (g.val*y.val) = _
      group
    rw [he]
    simp only [List.map_eq_nil_iff,e,false_or]
    split <;> rfl

theorem anchor_le (hM : ∀ x : G, x ∈ M ∨ x⁻¹ ∈ M) {l : List M} {y : M}
    (hy : y ∈ l) : (anchor M l).val⁻¹ * y.val ∈ M := by
  induction l with
  | nil => simp at hy
  | cons x l ih =>
    rw [anchor]
    split
    next e =>
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [inv_mul_cancel]; exact M.one_mem
      rcases e with e|e
      · simp [e] at hy
      have h := M.mul_mem e (ih hy)
      rwa [mul_assoc,mul_inv_cancel_left] at h
    next e =>
      rcases List.mem_cons.mp hy with rfl|hy
      · have h := (hM _).resolve_left (fun h => e (.inr h))
        rwa [mul_inv_rev,inv_inv] at h
      exact ih hy

def diff (x y : M) : M :=
  if e : x.val⁻¹ * y.val ∈ M then ⟨_,e⟩ else 1

def normalize (l : List M) : List M := l.map (diff M (anchor M l))

theorem normalize_mul (g : M) (l : List M) :
    normalize M (l.map (g*·)) = normalize M l := by
  by_cases h : l = []
  · simp [h,normalize]
  rw [normalize,anchor_mul M g h,List.map_map,normalize]
  apply List.map_congr_left
  intro y _
  change diff M (g*anchor M l) (g*y) = _
  have he (x : M) : (g*x).val⁻¹ * (g*y).val = x.val⁻¹ * y.val := by
    change (g.val*x.val)⁻¹ * (g.val*y.val) = _
    group
  simp only [diff,he]

theorem denormalize (hM : ∀ x : G, x ∈ M ∨ x⁻¹ ∈ M) (l : List M) :
    (normalize M l).map (anchor M l * ·) = l := by
  rw [normalize,List.map_map]
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro y hy
  simp only [Function.comp_apply,diff,dite_eq_left (anchor_le M hM hy),id_eq]
  exact Subtype.ext (mul_inv_cancel_left _ _)

theorem finite_lists {X : Type} (s : Set X) (hs : s.Finite) (n : ℕ) :
    {l : List X | l.length = n ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  induction n with
  | zero =>
    exact (finite_singleton ([] : List X)).subset fun l hl =>
      mem_singleton_iff.mpr (List.length_eq_zero_iff.mp hl.1)
  | succ n ih =>
    refine ((hs.prod ih).image (fun p => p.1 :: p.2)).subset ?_
    rintro (_|⟨x,l⟩) ⟨h,h'⟩
    · simp at h
    exact ⟨(x,l),⟨h' x List.mem_cons_self,Nat.succ.inj h,
      fun y hy => h' y (List.mem_cons_of_mem _ hy)⟩,rfl⟩

theorem finite_normalized (hM : ∀ x : G, x ∈ M ∨ x⁻¹ ∈ M) (n : ℕ)
    (S : Set G) (hS : S.Finite) :
    (normalize M '' {l : List M | l.length = n ∧ Small (Bounded M S) l}).Finite := by
  have hs : (Subtype.val ⁻¹' S : Set M).Finite := hS.preimage Subtype.val_injective.injOn
  refine (finite_lists _ hs n).subset ?_
  rintro _ ⟨l,⟨hl,hs⟩,rfl⟩
  refine ⟨by simp [normalize,hl],?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simp only [Set.mem_preimage,diff,dite_eq_left (anchor_le M hM hy)]
  exact hs _ (anchor_mem M (List.ne_nil_of_mem hy)) _ hy

variable (R : Type) [CommRing R] (hM : ∀ x : G, x ∈ M ∨ x⁻¹ ∈ M)

include hM in
/-- Small tuples have finitely many normalized representatives. Their
translates generate the controlled module of chains. -/
theorem small_generators (n : ℕ) (S : Set G) (hS : S.Finite) :
    ∃ k, ∃ f : Resolution.Free M R k →ₗ[R] Chain M R,
      (∀ g u, f (Resolution.act g u) = push (g*·) (f u)) ∧
      ∀ c, Controlled (Bounded M S) (n+1) c → c ∈ f.range := by
  let A := normalize M '' {l : List M | l.length = n+1 ∧ Small (Bounded M S) l}
  let _ : Fintype A := (finite_normalized M hM (n+1) S hS).fintype
  let e := Fintype.equivFin A
  let B (i : M × Fin (Fintype.card A)) := (e.symm i.2).val.map (i.1 * ·)
  let f : Resolution.Free M R (Fintype.card A) →ₗ[R] Chain M R :=
    Finsupp.linearCombination R (fun i => unit (B i))
  refine ⟨_,f,?_,?_⟩
  · intro g
    suffices f.comp (act g) = (push (g*·)).comp f from fun u => DFunLike.congr_fun this u
    apply Finsupp.lhom_ext
    rintro ⟨x,i⟩ b
    simp only [LinearMap.comp_apply,act,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      f,Finsupp.linearCombination_single,map_smul,push_unit,B,List.map_map]
    refine congrArg (fun l => b • (unit l : Chain M R)) ?_
    exact List.map_congr_left fun y _ => mul_assoc g x y
  · intro c hc
    refine chain_induction (P:=fun b => b ∈ f.range) c f.range.zero_mem
      (fun _ _ => f.range.add_mem) (fun r _ h => f.range.smul_mem r h) ?_
    intro l hl
    let a : A := ⟨normalize M l,l,hc l hl,rfl⟩
    refine LinearMap.mem_range.mpr ⟨Finsupp.single (anchor M l,e a) 1,?_⟩
    simp only [f,Finsupp.linearCombination_single,one_smul,B,Equiv.symm_apply_apply]
    exact congrArg unit (denormalize M hM l)

private theorem action_mul {k : ℕ} (g h : M) (x : Resolution.Free M R k) :
    act (g*h) x = act g (act h x) := by
  have e : act (R:=R) (k:=k) (g*h) = (act g).comp (act h) := by
    apply Finsupp.lhom_ext
    intro i b
    simp only [LinearMap.comp_apply,act,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      mul_assoc]
  exact DFunLike.congr_fun e x

include hM in
/-- Equivariant lifting on augmented tuple chains. The empty tuple has
to map to zero, all nonempty tuples have an equivariant anchor. -/
theorem equivariant_lift {N : Type} [AddCommGroup N] [Module R N]
    {ρ : M → N →ₗ[R] N} (p : Resolution.Cover ρ) (f : Chain M R →ₗ[R] N)
    (ef : ∀ g u, f (push (g*·) u) = ρ g (f u)) (z : f (unit []) = 0) :
    ∃ h : Chain M R →ₗ[R] Resolution.Free M R p.rank,
      (∀ g u, h (push (g*·) u) = Resolution.act g (h u)) ∧ ∀ c, p.proj (h c) = f c := by
  choose w hw using fun l : List M => p.onto (f (unit l))
  let F (l : List M) := if l = [] then 0 else act (anchor M l) (w (normalize M l))
  let h : Chain M R →ₗ[R] Resolution.Free M R p.rank := Finsupp.linearCombination R F
  have hu (l) : h (unit l) = F l := by
    rw [show h = Finsupp.linearCombination R F from rfl,unit,Finsupp.linearCombination_single,one_smul]
  refine ⟨h,?_,?_⟩
  · intro g
    suffices h.comp (push (g*·)) = (act g).comp h from fun x => DFunLike.congr_fun this x
    apply chain_ext
    intro l
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_unit,hu,hu]
    by_cases he : l = []
    · simp [he,F]
    simp only [F,List.map_eq_nil_iff,he,ite_false,anchor_mul M g he,normalize_mul,action_mul]
  · suffices p.proj.comp h = f from fun x => DFunLike.congr_fun this x
    apply chain_ext
    intro l
    rw [LinearMap.comp_apply,hu]
    by_cases he : l = []
    · simp [he,F,z]
    rw [show F l = _ from ite_eq_right he,p.equiv,hw,← ef,push_unit,denormalize M hM l]

end
end Schesler.Rips
