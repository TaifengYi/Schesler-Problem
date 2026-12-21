/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CWProduct
public import ActionCriterion

@[expose] public section


open Function Metric Topology Set

namespace Schesler
noncomputable section

variable {G H : Type} [Group G] [Group H] {m : ℕ}

namespace WeakProd
variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
    {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)}

private def productAction (r : G → E → E) (s : H → Y → Y)
    (g : G × H) (x : WeakProd d c) : WeakProd d c :=
  ⟨r g.1 x.fst,s g.2 x.snd⟩

variable [T2Space E] [T2Space Y] {r : G → E → E} {s : H → Y → Y}

omit [Group G] [Group H] in
private theorem transport_chart {k j : ℕ} {a a' : d.cell k} {b b' : c.cell j}
    {g : G} {h : H}
    (ha : ∀ z ∈ closedBall 0 1, r g (d.map k a z) = d.map k a' z)
    (hb : ∀ z ∈ closedBall 0 1, s h (c.map j b z) = c.map j b' z) :
    ∀ z ∈ closedBall 0 1,
      productAction r s (g,h)
        ((cw d c).map (k+j) (⟨k,j,rfl,a,b⟩ : PairCell d c (k+j)) z) =
      (cw d c).map (k+j) (⟨k,j,rfl,a',b'⟩ : PairCell d c (k+j)) z := by
  intro z hz
  obtain ⟨p,hp⟩ := (Prism.combine k j).surjective ⟨z,hz⟩
  have he : (Prism.combine k j p).val = z := congrArg Subtype.val hp
  rw [← he,pair_chart,pair_chart]
  exact congrArg₂ WeakProd.mk (ha p.1 p.1.property) (hb p.2 p.2.property)

omit [Group G] [T2Space E] in
private theorem codes (d : CWComplex (univ : Set E)) (r : G → E → E)
    (ho : ∀ n ≤ m, Few (fun i j : d.cell n => ∃ g, ∀ z ∈ closedBall 0 1,
      r g (d.map n i z) = d.map n j z)) :
    ∃ (A : Type) (_ : Finite A) (a : ∀ n, n ≤ m → d.cell n → A),
      ∀ n (hn : n ≤ m) (x y : d.cell n), a n hn x = a n hn y →
        ∃ g, ∀ z ∈ closedBall 0 1, r g (d.map n x z) = d.map n y z := by
  choose N code hcode using fun n : Fin (m+1) => ho n.val (Nat.lt_succ_iff.mp n.isLt)
  let A := Σ n : Fin (m+1), Fin (N n)
  refine ⟨A,inferInstance,fun n hn x =>
    ⟨⟨n,Nat.lt_succ_iff.mpr hn⟩,code ⟨n,Nat.lt_succ_iff.mpr hn⟩ x⟩,
    fun n hn x y e => ?_⟩
  exact hcode ⟨n,Nat.lt_succ_iff.mpr hn⟩ x y (eq_of_heq (Sigma.mk.inj e).2)

omit [Group G] [Group H] in
private theorem product_few (d : CWComplex (univ : Set E)) (c : CWComplex (univ : Set Y))
    (hr : ∀ n ≤ m, Few (fun i j : d.cell n => ∃ g, ∀ z ∈ closedBall 0 1,
      r g (d.map n i z) = d.map n j z))
    (hs : ∀ n ≤ m, Few (fun i j : c.cell n => ∃ h, ∀ z ∈ closedBall 0 1,
      s h (c.map n i z) = c.map n j z)) (n : ℕ) (hn : n ≤ m) :
    Few (fun i j : PairCell d c n => ∃ g, ∀ z ∈ closedBall 0 1,
      productAction r s g ((cw d c).map n i z) = (cw d c).map n j z) := by
  classical
  obtain ⟨A,_,p,hp⟩ := codes d r hr
  obtain ⟨B,_,q,hq⟩ := codes c s hs
  let T := Fin (m+1) × A × B
  let code (i : PairCell d c n) : T :=
    ⟨⟨i.k,by have := i.dim;omega⟩,p i.k (by have := i.dim;omega) i.left,
      q i.j (by have := i.dim;omega) i.right⟩
  let := Fintype.ofFinite T
  let e := Fintype.equivFin T
  refine ⟨_,fun i => e (code i),?_⟩
  rintro ⟨k,j,rfl,a,b⟩ ⟨u,v,e',a',b'⟩ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj (e.injective h)
  have ku : k = u := congrArg Fin.val h1
  subst u
  have jv : j = v := (Nat.add_left_cancel e').symm
  subst v
  obtain ⟨h3,h4⟩ := Prod.mk.inj h2
  obtain ⟨g,hg⟩ := hp k (by omega) a a' h3
  obtain ⟨t,ht⟩ := hq j (by omega) b b' h4
  exact ⟨(g,t),transport_chart (d := d) (c := c) (r := r) (s := s) hg ht⟩

/-- Product closure for the geometric definition of type F, with the
weak topology on the product of the covering complexes. -/
theorem product_typeF (hg : TypeF G m) (hh : TypeF H m) : TypeF (G × H) m := by
  obtain ⟨E,te,t2e,ce,d,r,r1,rm,rc,rf,_,rt,ro⟩ := (typeF_iff_action G m).mp hg
  obtain ⟨Y,ty,t2y,cy,c,s,s1,sm,sc,sf,_,st,so⟩ := (typeF_iff_action H m).mp hh
  let a := productAction (d := d) (c := c) r s
  have unit (x : WeakProd d c) : a 1 x = x := congrArg₂ WeakProd.mk (r1 x.fst) (s1 x.snd)
  have mul (g h : G × H) (x : WeakProd d c) : a (g*h) x = a g (a h x) :=
    congrArg₂ WeakProd.mk (rm _ _ _) (sm _ _ _)
  have cont (g : G × H) : Continuous (a g) := by
    apply continuous_out
    intro k j i l
    have c₁ := (rc g.1).comp ((d.continuousOn k i).domRestrict.comp (_root_.continuous_fst (Y := Prism.Disk j)))
    have c₂ := (sc g.2).comp ((c.continuousOn j l).domRestrict.comp (_root_.continuous_snd (X := Prism.Disk k)))
    exact continuous_mk c₁ c₂
  have free (g : G × H) (x : WeakProd d c) (e : a g x = x) : g = 1 :=
    Prod.ext (rf _ _ (congrArg WeakProd.fst e)) (sf _ _ (congrArg WeakProd.snd e))
  have cells (g : G × H) (n : ℕ) (i : PairCell d c n) :
      ∃ j : PairCell d c n, ∀ z ∈ closedBall 0 1,
        a g ((cw d c).map n i z) = (cw d c).map n j z := by
    obtain ⟨k,l,rfl,x,y⟩ := i
    obtain ⟨x',hx⟩ := rt g.1 k x
    obtain ⟨y',hy⟩ := st g.2 l y
    exact ⟨⟨k,l,rfl,x',y'⟩,transport_chart (d := d) (c := c) (r := r) (s := s) hx hy⟩
  exact (typeF_iff_action (G × H) m).mpr
    ⟨WeakProd d c,inferInstance,inferInstance,inferInstance,cw d c,a,unit,mul,cont,free,
      proper_of_free_cells (cw d c) a unit mul cont free cells,cells,product_few d c ro so⟩

end WeakProd

theorem TypeF.prod (hg : TypeF G m) (hh : TypeF H m) : TypeF (G × H) m :=
  WeakProd.product_typeF hg hh

theorem AllF.prod (hg : AllF G) (hh : AllF H) : AllF (G × H) :=
  fun m => (hg m).prod (hh m)

theorem AllF.transport (e : G ≃* H) (hg : AllF G) : AllF H := by
  intro m
  obtain ⟨Y,t,t2,c,d,fin,⟨y,⟨φ⟩⟩,cov⟩ := hg m
  exact ⟨Y,t,t2,c,d,fin,⟨y,⟨φ.trans e⟩⟩,cov⟩

theorem AllF.power (hg : AllF G) (r : ℕ) : AllF (Fin (r+1) → G) := by
  induction r with
  | zero =>
    let e : G ≃* (Fin 1 → G) :=
      { toFun := fun x _ => x
        invFun := fun x => x 0
        left_inv := fun _ => rfl
        right_inv := fun x => funext fun i => congrArg x (Subsingleton.elim _ _)
        map_mul' := fun _ _ => rfl }
    exact hg.transport e
  | succ n ih =>
    let e : G × (Fin (n+1) → G) ≃* (Fin (n+1+1) → G) :=
      { toEquiv := Fin.consEquiv (fun _ => G)
        map_mul' := by
          intro x y
          funext i
          cases i using Fin.cases <;> rfl }
    exact (hg.prod ih).transport e

theorem DyadicAction.brown_of_one (hf : AllF (Fin 1 → DyadicAction.F)) :
    DyadicAction.BrownInput := by
  let e : (Fin 1 → DyadicAction.F) ≃* DyadicAction.F :=
    { toFun := fun x => x 0
      invFun := fun x _ => x
      left_inv := fun x => funext fun i => congrArg x (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact (hf.transport e).power

end
end Schesler
