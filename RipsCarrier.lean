/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsBasic
public import RipsDiagram

@[expose] public section


namespace Schesler.Rips
noncomputable section
variable {I X R : Type} [CommRing R]

theorem on_support {c : Chain I R} {f g : Chain I R →ₗ[R] Chain X R}
    (h : ∀ l ∈ c.support, f (unit l) = g (unit l)) : f c = g c := by
  apply chain_induction (P := fun q => f q = g q) c (by simp) _ _ h
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  · intro r a ha
    rw [map_smul,map_smul,ha]

private def Carried (P : List I → X → Prop) (l : List I) (n : ℕ) (c : Chain X R) :=
  Holds (fun t => t.length = n ∧ ∀ x ∈ t, P l x) c

/-- A chain homotopy carried by a nested family of full simplices.
The contraction on each tuple is the cone at its first vertex. -/
private theorem carrier (P : List I → X → Prop)
    (mono : ∀ l t : List I, t.Sublist l → ∀ x, P t x → P l x)
    (a : I → X) (pa : ∀ l : List I, ∀ i ∈ l, P l (a i))
    (F : Chain I R →ₗ[R] Chain X R) (N : ℕ)
    (fe : F (unit []) = unit [])
    (fd : ∀ l : List I, l.length ≤ N → d (F (unit l)) = F (bd l))
    (fp : ∀ l : List I, l.length ≤ N → Carried P l l.length (F (unit l))) :
    ∃ H : Chain I R →ₗ[R] Chain X R, ∀ l : List I, l.length ≤ N →
      d (H (unit l)) = push a (unit l) - F (unit l) - H (bd l) ∧
      Carried P l (l.length+1) (H (unit l)) := by
  induction N with
  | zero =>
    refine ⟨0,fun l hl => ?_⟩
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    exact ⟨by simp [fe],Holds.zero _⟩
  | succ n ih =>
    obtain ⟨H,hH⟩ := ih (fun l h => fd l (Nat.le_succ_of_le h))
      (fun l h => fp l (Nat.le_succ_of_le h))
    let A : Chain I R →ₗ[R] Chain X R := push a - F - H.comp d
    have e (c) : A c = push a c - F c - H (d c) := rfl
    let φ : List I → Chain X R := fun l =>
      if l.length ≤ n then H (unit l) else
      match l with
      | [] => 0
      | i::_ => cone (a i) (A (unit l))
    let K := Finsupp.linearCombination R φ
    have ek (l : List I) : K (unit l) = φ l := by
      rw [unit,Finsupp.linearCombination_single,one_smul]
    have eq (l : List I) (hl : l.length ≤ n) : K (unit l) = H (unit l) := by
      rw [ek]
      exact ite_eq_left hl
    refine ⟨K,fun l hl => ?_⟩
    have bs (t) (ht : t ∈ (bd l : Chain I R).support) : t.length ≤ n := by
      have h := (Holds.bd l _ ht).2
      omega
    have be : K (bd l) = H (bd l) := on_support (fun t ht => eq t (bs t ht))
    rw [be]
    by_cases lt : l.length ≤ n
    · rw [eq l lt]
      exact hH l lt
    have bh : d (H (bd l)) = A (bd l) := by
      apply on_support (f:=d.comp H) (g:=A)
      intro t ht
      rw [LinearMap.comp_apply,e,d_unit]
      exact (hH t (bs t ht)).1
    have da : d (A (unit l)) = 0 := by
      rw [e,d_unit,map_sub,map_sub,d_push,d_unit,fd l hl,bh,e,d_bd,map_zero,sub_zero,sub_self]
    have ca : Carried P l l.length (A (unit l)) := by
      rw [e,d_unit]
      refine Holds.sub (Holds.sub ?_ (fp l hl)) ?_
      · rw [push_unit]
        refine Holds.unit ⟨List.length_map _,?_⟩
        intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        exact pa l i hi
      · refine (Holds.bd l).map H ?_
        intro t ht
        have h : t.length ≤ n := by have := ht.2; omega
        exact Holds.mono (hH t h).2 fun u hu =>
          ⟨hu.1.trans ht.2,fun x hx => mono l t ht.1 x (hu.2 x hx)⟩
    obtain _|⟨i,t⟩ := l
    · simp at lt
    have hk : K (unit (i::t)) = cone (a i) (A (unit (i::t))) := by
      rw [ek]
      exact ite_eq_right lt
    rw [hk,d_cone,da,map_zero,sub_zero]
    refine ⟨by rw [e,d_unit],Holds.cone ca (a i) ?_⟩
    intro q hq
    refine ⟨congrArg Nat.succ hq.1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|h
    · exact pa _ _ List.mem_cons_self
    · exact hq.2 _ h

variable [Fintype I]

def carrierSet (a : I → X) (f : (I → ℝ) → X) (l : List I) (x : X) :=
  (∃ i ∈ l, a i = x) ∨ ∃ y ∈ Face l, f y = x

/-- The original labels and the labels of a facewise subdivision
give homologous cycles. Each correction term stays over its original face. -/
theorem carrier_cycle {N : ℕ} (a : I → X) (f : (I → ℝ) → X)
    {u : Chain I R →ₗ[R] Chain (I → ℝ) R} {ε : ℝ}
    (ue : u (unit []) = unit [])
    (hu : ∀ l : List I, l.length ≤ N → d (u (unit l)) = u (bd l) ∧
      Controlled (fun x y => x ∈ Face l ∧ y ∈ Face l ∧ dist x y < ε) l.length (u (unit l)))
    {E : I → I → Prop} {D : X → X → Prop}
    (hc : ∀ l : List I, l.length = N → Small E l → ∀ x, carrierSet a f l x → ∀ y, carrierSet a f l y → D x y)
    (c : Chain I R) (h : Controlled E N c) (dc : d c = 0) :
    ∃ b : Chain X R, Controlled D (N+1) b ∧ d b = push a c - push f (u c) := by
  let F := (push f).comp u
  have mono (l t : List I) (s : t.Sublist l) (x) (hx : carrierSet a f t x) : carrierSet a f l x := by
    rcases hx with ⟨i,hi,rfl⟩ | ⟨y,hy,rfl⟩
    · exact .inl ⟨_,s.subset hi,rfl⟩
    · exact .inr ⟨y,⟨hy.1,hy.2.1,fun i e => s.subset (hy.2.2 i e)⟩,rfl⟩
  have fp (l : List I) (hl : l.length ≤ N) : Carried (carrierSet a f) l l.length (F (unit l)) := by
    refine Holds.push (hu l hl).2 f ?_
    intro t ht
    refine ⟨(List.length_map _).trans ht.1,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact .inr ⟨y,(ht.2 y hy y hy).1,rfl⟩
  obtain ⟨H,hH⟩ := carrier _ mono a (fun _ i hi => .inl ⟨i,hi,rfl⟩) F N
    (by simp [F,ue]) (fun l hl => by simp only [F,LinearMap.comp_apply,d_push,(hu l hl).1]) fp
  refine ⟨H c,Holds.map h H ?_,?_⟩
  · intro l hl
    exact Holds.mono (hH l hl.1.le).2 fun t ht =>
      ⟨ht.1.trans (congrArg Nat.succ hl.1),fun x hx y hy =>
        hc l hl.1 hl.2 _ (ht.2 x hx) _ (ht.2 y hy)⟩
  · have e : d (H c) = push a c - F c - H (d c) := by
      refine on_support (c:=c) (f:=d.comp H) (g:=push a - F - H.comp d) ?_
      intro l hl
      simp only [LinearMap.comp_apply,LinearMap.sub_apply,d_unit]
      exact (hH l (h l hl).1.le).1
    rw [e,dc,map_zero,sub_zero]
    rfl

end
end Schesler.Rips
