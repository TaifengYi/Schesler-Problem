/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution

@[expose] public section

open Function
namespace Schesler.Resolution
noncomputable section

namespace Ascent

variable {J K I R M N : Type} [Monoid J] [Monoid K] [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {ρ : K → M →ₗ[R] M} {σ : J → N →ₗ[R] N}

private theorem act_basis {k : ℕ} (g : J) (i : J × Fin k) (a : R) :
    act g (Finsupp.single i a) = Finsupp.single (g * i.1, i.2) a := by
  rw [act,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

private theorem act_comp {k : ℕ} (g h : J) (u : Free J R k) :
    act (g*h) u = act g (act h u) := by
  have e : act (R:=R) (k:=k) (g*h) = (act g).comp (act h) := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply, act_basis, mul_assoc]
  exact DFunLike.congr_fun e u

/-- Lift a map from a finite free module along a surjection. The target
and source actions need not arise from the same ambient monoid. -/
private theorem liftMap {k : ℕ} (τ : J → N →ₗ[R] N) (ψ : J → M →ₗ[R] M)
    (hm : ∀ g h x, τ (g*h) x = τ g (τ h x))
    (p : N →ₗ[R] M) (hp : Surjective p) (he : ∀ g x, p (τ g x) = ψ g (p x))
    (f : Free J R k →ₗ[R] M) (hf : ∀ g x, f (act g x) = ψ g (f x)) :
    ∃ a : Free J R k →ₗ[R] N, (∀ x, p (a x) = f x) ∧ ∀ g x, a (act g x) = τ g (a x) := by
  choose w hw using fun i : Fin k => hp (f (Finsupp.single (1,i) 1))
  let a : Free J R k →ₗ[R] N :=
    Finsupp.linearCombination R fun i : J × Fin k => τ i.1 (w i.2)
  refine ⟨a,?_,?_⟩
  · suffices p.comp a = f from fun x => DFunLike.congr_fun this x
    apply Finsupp.lhom_ext
    rintro ⟨g,i⟩ b
    simp only [LinearMap.comp_apply, a, Finsupp.linearCombination_single, map_smul,
      he, hw, ← hf, act_basis, mul_one]
    rw [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
  · intro g
    suffices a.comp (act g) = (τ g).comp a from fun x => DFunLike.congr_fun this x
    apply Finsupp.lhom_ext
    rintro ⟨h,i⟩ b
    simp only [LinearMap.comp_apply, a, act_basis, Finsupp.linearCombination_single, map_smul, hm]

/-- The restriction of M splits off N plus a finite free J-module.
Keeping the extra free summand explicit avoids any cancellation assumption. -/
private structure Splitting (ι : J →* K) (ρ : K → M →ₗ[R] M) (σ : J → N →ₗ[R] N) where
  k : ℕ
  i : M →ₗ[R] N
  r : N →ₗ[R] M
  u : M →ₗ[R] Free J R k
  v : Free J R k →ₗ[R] M
  ei : ∀ g x, i (ρ (ι g) x) = σ g (i x)
  er : ∀ g x, r (σ g x) = ρ (ι g) (r x)
  eu : ∀ g x, u (ρ (ι g) x) = act g (u x)
  ev : ∀ g x, v (act g x) = ρ (ι g) (v x)
  split : ∀ x, r (i x) + v (u x) = x

variable {ι : J →* K}

/-- The two sets of J-generators also generate M over K. -/
private theorem sourceCover (s : Splitting ι ρ σ)
    (hm : ∀ g h x, ρ (g*h) x = ρ g (ρ h x)) (p : Cover σ) :
    Nonempty (Cover ρ) := by
  let a : Fin p.rank → M := fun i => s.r (p.proj (Finsupp.single (1,i) 1))
  let b : Fin s.k → M := fun i => s.v (Finsupp.single (1,i) 1)
  let q : Free K R (p.rank+s.k) →ₗ[R] M :=
    Finsupp.linearCombination R fun i : K × Fin (p.rank+s.k) => ρ i.1 (Fin.append a b i.2)
  refine ⟨⟨p.rank+s.k,q,?_,?_⟩⟩
  · intro x
    have ha (w : Free J R p.rank) : s.r (p.proj w) ∈ q.range := by
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [map_add,map_add]; exact q.range.add_mem hu hv
      | single i c =>
        obtain ⟨g,i⟩ := i
        refine LinearMap.mem_range.mpr ⟨Finsupp.single (ι g,Fin.castAdd s.k i) c,?_⟩
        simp only [q,Finsupp.linearCombination_single,Fin.append_left,a,
          ← s.er,← p.equiv,act_basis,mul_one,← map_smul,Finsupp.smul_single,smul_eq_mul]
    have hb (w : Free J R s.k) : s.v w ∈ q.range := by
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [map_add]; exact q.range.add_mem hu hv
      | single i c =>
        obtain ⟨g,i⟩ := i
        refine LinearMap.mem_range.mpr ⟨Finsupp.single (ι g,Fin.natAdd p.rank i) c,?_⟩
        simp only [q,Finsupp.linearCombination_single,Fin.append_right,b,
          ← s.ev,act_basis,mul_one,← map_smul,Finsupp.smul_single,smul_eq_mul]
    obtain ⟨y,hy⟩ := p.onto (s.i x)
    have h := q.range.add_mem (ha y) (hb (s.u x))
    rw [hy,s.split] at h
    exact LinearMap.mem_range.mp h
  · intro g
    suffices q.comp (act g) = (ρ g).comp q from fun x => DFunLike.congr_fun this x
    apply Finsupp.lhom_ext
    rintro ⟨h,i⟩ c
    simp only [LinearMap.comp_apply, q, act_basis, Finsupp.linearCombination_single,
      map_smul, hm]

/-- Under a finite transversal, a finite free K-module has a finite free
J-basis, obtained by multiplying basis vectors by the representatives. -/
private theorem restrictedBasis [Fintype I] (ι : J →* K) (r : I → K)
    (he : Bijective (fun p : J × I => ι p.1 * r p.2)) (R : Type) [CommRing R] (k : ℕ) :
    ∃ e : Free J R (Fintype.card (I × Fin k)) ≃ₗ[R] Free K R k,
      ∀ g x, e (act g x) = act (ι g) (e x) := by
  let d := (Fintype.equivFin (I × Fin k)).symm
  let a : J × Fin (Fintype.card (I × Fin k)) ≃ K × Fin k :=
    ((Equiv.prodCongr (Equiv.refl J) d).trans (Equiv.prodAssoc J I (Fin k)).symm).trans
      (Equiv.prodCongr (Equiv.ofBijective _ he) (Equiv.refl (Fin k)))
  refine ⟨Finsupp.domLCongr a,?_⟩
  intro g x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]
  | single i b =>
    obtain ⟨j,s⟩ := i
    rw [act_basis,Finsupp.domLCongr_single,Finsupp.domLCongr_single,act_basis]
    change Finsupp.single (ι (g*j) * r (d s).1,(d s).2) b =
      Finsupp.single (ι g * (ι j * r (d s).1),(d s).2) b
    rw [map_mul,mul_assoc]

/-- Schanuel's argument in the direction needed for ascent. Lifts in
both directions give maps between kernels. The error in their composite
factors through the restricted free module of the new cover. -/
private theorem kernelSplitting (s : Splitting ι ρ σ) (p : Cover σ) (q : Cover ρ)
    {k : ℕ} (e : Free J R k ≃ₗ[R] Free K R q.rank)
    (he : ∀ g x, e (act g x) = act (ι g) (e x)) :
    Nonempty (Splitting (R:=R) (M:=q.proj.ker) (N:=p.proj.ker) ι (kerAct q) (kerAct p)) := by
  have hes (g : J) (x : Free K R q.rank) : e.symm (act (ι g) x) = act g (e.symm x) := by
    rw [e.symm_apply_eq,he,e.apply_symm_apply]
  have hq (g h : J) (x : Free K R q.rank) :
      act (ι (g*h)) x = act (ι g) (act (ι h) x) := by rw [map_mul, act_comp]
  obtain ⟨a,ha,ea⟩ := liftMap act σ act_comp p.proj p.onto p.equiv
    (s.i.comp (q.proj.comp e.toLinearMap)) (by
      intro g x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, q.equiv, s.ei])
  obtain ⟨b,hb,eb⟩ := liftMap (fun g => act (ι g)) (fun g => ρ (ι g)) hq
    q.proj q.onto (fun g => q.equiv (ι g)) (s.r.comp p.proj) (by
      intro g x
      simp only [LinearMap.comp_apply,p.equiv,s.er])
  obtain ⟨c,hc,ec⟩ := liftMap (fun g => act (ι g)) (fun g => ρ (ι g)) hq
    q.proj q.onto (fun g => q.equiv (ι g)) s.v s.ev
  let δ : Free J R k →ₗ[R] Free K R q.rank :=
    e.toLinearMap - b.comp a - c.comp (s.u.comp (q.proj.comp e.toLinearMap))
  have hδ (x) : δ x ∈ q.proj.ker := by
    change q.proj (e x - b (a x) - c (s.u (q.proj (e x)))) = 0
    simp only [map_sub,map_add,hb,hc,LinearMap.comp_apply,ha,LinearEquiv.coe_toLinearMap,
      sub_sub, s.split, sub_self]
  have hi (x : q.proj.ker) : a (e.symm x.val) ∈ p.proj.ker := by
    rw [LinearMap.mem_ker,ha]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply,
      LinearMap.mem_ker.mp x.property,map_zero]
  have hr (x : p.proj.ker) : b x.val ∈ q.proj.ker := by
    rw [LinearMap.mem_ker,hb,LinearMap.comp_apply, LinearMap.mem_ker.mp x.property,map_zero]
  refine ⟨{
    k := k
    i := (a.comp (e.symm.toLinearMap.comp q.proj.ker.subtype)).codRestrict _ hi
    r := (b.comp p.proj.ker.subtype).codRestrict _ hr
    u := e.symm.toLinearMap.comp q.proj.ker.subtype
    v := δ.codRestrict _ hδ
    ei := ?_
    er := ?_
    eu := fun g x => hes g x.val
    ev := ?_
    split := ?_ }⟩
  · intro g x
    apply Subtype.ext
    change a (e.symm (act (ι g) x.val)) = act g (a (e.symm x.val))
    rw [hes,ea]
  · exact fun g x => Subtype.ext (eb g x.val)
  · intro g x
    apply Subtype.ext
    change δ (act g x) = act (ι g) (δ x)
    simp only [δ, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, ea,
      eb, q.equiv, s.eu, ec, map_sub]
  · intro x
    apply Subtype.ext
    change b (a (e.symm x.val)) + δ (e.symm x.val) = x.val
    simp only [δ, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      e.apply_symm_apply, LinearMap.mem_ker.mp x.property, map_zero, sub_zero, add_sub_cancel]

private theorem ascend [Fintype I] (r : I → K)
    (he : Bijective (fun p : J × I => ι p.1 * r p.2)) {n : ℕ}
    (hm : ∀ g h x, ρ (g*h) x = ρ g (ρ h x)) (s : Splitting ι ρ σ) (h : finiteRes J R n N σ) :
    finiteRes K R n M ρ := by
  induction n generalizing M N with
  | zero =>
    obtain ⟨p⟩ := h
    exact sourceCover s hm p
  | succ n ih =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q⟩ := sourceCover s hm p
    obtain ⟨e,he'⟩ := restrictedBasis ι r he R q.rank
    obtain ⟨t⟩ := kernelSplitting s p q e he'
    exact ⟨q,ih (fun g k x => Subtype.ext (act_comp g k x.val)) t hp⟩

/-- If the restricted module is a direct summand of an FPₙ module, then
the ambient module itself is FPₙ. The identity inclusion gives closure
under direct summands. -/
theorem finiteRes_of_retraction [Fintype I] (ι : J →* K) (r : I → K)
    (he : Bijective (fun p : J × I => ι p.1 * r p.2)) {n : ℕ}
    (hm : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (i : M →ₗ[R] N) (b : N →ₗ[R] M)
    (hi : ∀ g x, i (ρ (ι g) x) = σ g (i x)) (hb : ∀ g x, b (σ g x) = ρ (ι g) (b x))
    (hs : ∀ x, b (i x) = x) (h : finiteRes J R n N σ) :
    finiteRes K R n M ρ := by
  apply ascend (ι:=ι) r he hm _ h
  exact ⟨0,i,b,0,0,hi,hb,by simp,by simp,by simp [hs]⟩

/-- Any finite free cover of an FPₙ₊₁ module has FPₙ kernel. -/
theorem finiteRes_kernel {n : ℕ} (p : Cover ρ) (h : finiteRes K R (n+1) M ρ) :
    finiteRes K R n p.proj.ker (kerAct p) := by
  obtain ⟨q,hq⟩ := h
  let s : Splitting (MonoidHom.id K) ρ ρ :=
    ⟨0,LinearMap.id,LinearMap.id,0,0,fun _ _ => rfl,fun _ _ => rfl,by simp,by simp,by simp⟩
  obtain ⟨t⟩ := kernelSplitting s q p (LinearEquiv.refl R (Free K R p.rank)) (fun _ _ => rfl)
  refine ascend (ι:=MonoidHom.id K) (fun _ : Unit => 1) ?_
    (fun g k x => Subtype.ext (act_comp g k x.val)) t hq
  simp only [MonoidHom.id_apply,mul_one]
  exact (Equiv.prodUnique K Unit).bijective

end Ascent

/-- Type FP ascends along a monoid map for which the ambient monoid
is a finite disjoint union of regular left orbits. -/
theorem typeFP_ascend {J K I R : Type} [Monoid J] [Monoid K] [Fintype I] [CommRing R]
    (ι : J →* K) (r : I → K) (he : Bijective (fun p : J × I => ι p.1 * r p.2)) {n : ℕ}
    (h : TypeFP J R n) : TypeFP K R n :=
  Ascent.finiteRes_of_retraction (ρ:=fun _ => LinearMap.id) (σ:=fun _ => LinearMap.id)
    ι r he (fun _ _ _ => rfl) LinearMap.id LinearMap.id (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) h

section Index
variable {J K R : Type} [Group J] [Group K] [CommRing R] {n : ℕ}

/-- Any finite-index embedding has a transversal of the required kind. -/
theorem finite_index_transversal (ι : J →* K) (hi : Injective ι) (hf : ι.range.index ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (r : I → K), Bijective (fun p : J × I => ι p.1 * r p.2) := by
  classical
  obtain ⟨T,ht,_⟩ := ι.range.exists_isComplement_right 1
  have : ι.range.FiniteIndex := Subgroup.finiteIndex_iff.mpr hf
  let e : J ≃ ι.range := Equiv.ofInjective ι hi
  refine ⟨T,ht.finite_right.fintype,Subtype.val,?_⟩
  exact Bijective.comp ht (Equiv.prodCongr e (Equiv.refl T)).bijective

/-- The homological version of finite-index invariance in every degree,
including degree zero and coefficients of arbitrary characteristic. -/
theorem typeFP_finite_index (ι : J →* K) (hi : Injective ι) (hf : ι.range.index ≠ 0) :
    TypeFP J R n ↔ TypeFP K R n := by
  obtain ⟨I,_,r,hr⟩ := finite_index_transversal ι hi hf
  exact ⟨typeFP_ascend ι r hr,Circle.typeFP_restrict ι r hr⟩

/-- Restriction and ascent for homological Sigma when all cosets meet
the kernel. No discreteness of the real character is required. -/
theorem homSigma_transversal {I : Type} [Fintype I] (ι : J →* K) (r : I → K)
    (he : Bijective (fun p : J × I => ι p.1 * r p.2))
    (χ : K → ℝ) (hc : RealCharacter K χ) (hz : ∀ i, χ (r i) = 0) :
    HomSigma J R (fun j => χ (ι j)) n ↔ HomSigma K R χ n := by
  have hc' : RealCharacter J (fun j => χ (ι j)) := by
    refine ⟨fun a b => by simp only [map_mul,hc.1],?_⟩
    obtain ⟨x,hx⟩ := hc.2
    obtain ⟨⟨g,i⟩,hg⟩ := he.2 x
    change ι g * r i = x at hg
    rw [← hg,hc.1,hz,add_zero] at hx
    exact ⟨g,hx⟩
  let j : nonnegative (fun g => χ (ι g)) hc' →* nonnegative χ hc :=
    { toFun := fun x => ⟨ι x.val,x.property⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun x y => Subtype.ext (map_mul ι x.val y.val) }
  let t : I → nonnegative χ hc := fun i => ⟨r i,le_of_eq (hz i).symm⟩
  have et : Bijective (fun p : nonnegative (fun g => χ (ι g)) hc' × I => j p.1 * t p.2) := by
    constructor
    · rintro ⟨x,i⟩ ⟨y,k⟩ hxy
      have e : (x.val,i) = (y.val,k) := he.1 (congrArg Subtype.val hxy)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Prod.mk.inj e).2
    · intro x
      obtain ⟨⟨y,i⟩,hy⟩ := he.2 x.val
      change ι y * r i = x.val at hy
      have hx : 0 ≤ χ x.val := x.property
      rw [← hy,hc.1,hz,add_zero] at hx
      exact ⟨(⟨y,hx⟩,i),Subtype.ext hy⟩
  exact ⟨fun ⟨_,h⟩ => ⟨hc,typeFP_ascend j t et h⟩,
    fun ⟨_,h⟩ => ⟨hc',Circle.typeFP_restrict j t et h⟩⟩

end Index
end
end Schesler.Resolution

namespace Schesler.Circle
noncomputable section
open Resolution DyadicAction SemidirectProduct

variable {d : ℕ} {R : Type} [CommRing R] {m : ℕ}

/-- The four cosets have representatives of height zero for every
character in the coordinate parametrization. -/
theorem homSigma_expanded_iff (w : Fin d → ℝ) (hw : w ≠ 0) :
    HomSigma (ProductGroup (expanded (circleGraph d))) R
      (fun g => evalR w g.right.1.2.toAdd) m ↔ HomSigma (G d) R (pull w) m := by
  obtain ⟨r,_,hr⟩ := includeExpanded_transversal (circleGraph d) (symmetry d)
  let t : HQ → G d := fun i => inr (r i)
  apply homSigma_transversal (includeExpanded (circleGraph d) (symmetry d)) t hr
    (pull w) (pull_real w hw)
  intro i
  change evalR w 0 = 0
  simp [evalR]

/-- The subgroup over an arbitrary lattice, inside the expanded product. -/
def expandedOver (D : AddSubgroup (Vec d)) : Subgroup (ProductGroup (expanded (circleGraph d))) :=
  preimageGroup (expanded (circleGraph d)) ((circleOver D).prod ⊤)

/-- All homological finiteness degrees are unchanged by adjoining the
two holonomy bits, even after imposing an arbitrary lattice restriction. -/
theorem typeFP_expandedOver_iff (D : AddSubgroup (Vec d)) :
    TypeFP (expandedOver D) R m ↔ TypeFP (overG D) R m := by
  let ι := includeExpanded (circleGraph d) (symmetry d)
  let j : expandedOver D →* overG D :=
    { toFun := fun g => ⟨ι g.val,g.property.1⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun g h => Subtype.ext (map_mul ι g.val h.val) }
  let f : overG D →* HQ := (extensionHol (circleGraph d) (symmetry d)).comp (overG D).subtype
  have hj : Injective j := fun _ _ h =>
    Subtype.ext (includeExpanded_injective _ _ (congrArg Subtype.val h))
  have he : j.range = f.ker := by
    ext g
    constructor
    · rintro ⟨x,rfl⟩
      exact extensionHol_includeExpanded _ _ x.val
    · intro hg
      have h : g.val ∈ ι.range := by
        rw [show ι.range = (extensionHol (circleGraph d) (symmetry d)).ker from
          includeExpanded_range _ _]
        exact hg
      obtain ⟨x,hx⟩ := h
      have hm : ι x ∈ overG D := hx.symm ▸ g.property
      exact ⟨⟨x,hm,trivial⟩,Subtype.ext hx⟩
  apply typeFP_finite_index j hj
  rw [he,Subgroup.index_ker]
  exact Nat.card_pos.ne'

private theorem transferTypeF {J K : Type} [Group J] [Group K] (e : J ≃* K) (h : TypeF J m) :
    TypeF K m := by
  obtain ⟨Y,t,t2,c,cw,fin,⟨y,⟨u⟩⟩,cov⟩ := h
  exact ⟨Y,t,t2,c,cw,fin,⟨y,⟨u.trans e⟩⟩,cov⟩

/-- The geometric lattice calculation on the expanded product does
not require geometric finite-index ascent. -/
theorem expandedOver_typeF (hd : 0 < d) (km : GraphWreathInput)
    (hm : ∀ s, AllF (mark s)) (D : AddSubgroup (Vec d)) (ha : Avoids D m) :
    TypeF (expandedOver D) m := by
  apply (restricted_criterion (expanded (circleGraph d)) ((circleOver D).prod ⊤) km _ m).mpr
  · intro n hn
    obtain ⟨k,c,hc⟩ := (circle_threshold hd D m).mpr ha n hn
    refine ⟨k,c,fun a b hab => ?_⟩
    obtain ⟨g,hg,h⟩ := hc a b hab
    exact ⟨(g,1),⟨hg,trivial⟩,h⟩
  · intro n a l
    let e : pointFix (circleGraph d) (circleOver D) a × hol.ker ≃*
        pointFix (expanded (circleGraph d)) ((circleOver D).prod ⊤) a :=
      { toFun := fun g => ⟨(g.1.val,g.2),⟨g.1.property.1,trivial⟩,g.1.property.2⟩
        invFun := fun g => (⟨g.val.1,g.property.1.1,g.property.2⟩,g.val.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact transferTypeF e (all_lattice km (circle_stabilizers_over km hm D a) l)

/-- The lattice FP formula uses the geometric comparison only on the
expanded product. Neither geometric finite-index hypothesis occurs. -/
theorem lattice_fp_formula (hd : 0 < d) (hb : BrownInput) (ht : AllF T)
    (km : GraphWreathInput) (cp : ComparisonInput) (R : Type) [CommRing R] [Nontrivial R]
    (D : AddSubgroup (Vec d)) (m : ℕ) :
    TypeFP (overG D) R m ↔ Avoids D m := by
  have hm := fun s => mark_all s circle_oligo (circleKeep_all hb ht km) km
  exact ⟨fun h => Classical.byContradiction (fun hn => overG_not_fp D m hn R h),
    fun ha => (typeFP_expandedOver_iff D).mp
      ((cp (expandedOver D) m R).1 (expandedOver_typeF hd km hm D ha))⟩

/-- The exact homological Sigma formula in every degree also bypasses
both geometric finite-index hypotheses. -/
theorem homological_sigma_formula (hd : 0 < d) (hb : BrownInput) (ht : AllF T)
    (km : GraphWreathInput) (ca : CentralActionInput) (cp : ComparisonInput)
    (R : Type) [CommRing R] [Nontrivial R] (w : Fin d → ℝ) (hw : w ≠ 0) (m : ℕ) :
    HomSigma (G d) R (pull w) m ↔
      ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v := by
  have hm := fun s => mark_all s circle_oligo (circleKeep_all hb ht km) km
  have hf : ∀ n, ∀ a : Fin n → Vertex d, AllF (pointFix (circleGraph d) ⊤ a) :=
    fun _ a => circle_stabilizers km hm a
  let L := circleGraph d
  have hall : AllF (ProductGroup (expanded L)) :=
    fun k => (km _ _ _ (expanded_fix_all L km hf) k).mpr (expanded_orbits L (circle_orbits hd k))
  exact ⟨pull_necessary R w m, fun h => (homSigma_expanded_iff w hw).mp
    ((cp _ m R).2 hall _ (expanded_sigma_positive hd km ca hf w hw m h))⟩

end
end Schesler.Circle
