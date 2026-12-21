/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution

@[expose] public section


namespace Schesler

/-- Transfer a nonzero central value from a finite-index subgroup. First
power the element into the normal core, then multiply its conjugates in
the abelian center of that core, one for each left coset. -/
theorem central_finite_index {G : Type} [Group G] {χ : G → ℝ} (hc : RealCharacter G χ)
    (H : Subgroup G) (hi : H.index ≠ 0)
    (he : ∃ g : H, χ g.val ≠ 0 ∧ ∀ h : H, Commute g h) :
    ∃ z : G, χ z ≠ 0 ∧ ∀ g, Commute z g := by
  classical
  obtain ⟨u,hu,cu⟩ := he
  let : H.FiniteIndex := ⟨hi⟩
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let N := H.normalCore
  let Z := Subgroup.center N
  let : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a) }
  let inc : Z →* G := N.subtype.comp Z.subtype
  have comm (a : G) (ha : a ∈ H) : Commute a (u.val ^ N.index) :=
    ((cu ⟨a,ha⟩).symm.map H.subtype).pow_right _
  let z : Z := ⟨⟨u.val ^ N.index,N.pow_index_mem _⟩,Subgroup.mem_center_iff.mpr
    fun a => Subtype.ext (comm _ (H.normalCore_le a.property)).eq⟩
  let act (a : G) : Z →* Z := MonoidHom.mk'
    (fun b : Z => ⟨MulAut.conjNormal a b.val,by
      change b.val ∈ Z.comap (MulAut.conjNormal (H := N) a).toMonoidHom
      rw [Subgroup.Characteristic.fixed (inferInstance : Z.Characteristic)]
      exact b.property⟩)
    (fun b c => Subtype.ext (map_mul (MulAut.conjNormal (H := N) a) b.val c.val))
  have act_eq (a : G) (b : Z) : inc (act a b) = a * inc b * a⁻¹ :=
    MulAut.conjNormal_apply a b.val
  choose r hr using (QuotientGroup.mk_surjective (s := H))
  let f (q : G ⧸ H) := act (r q) z
  have perm (a : G) (q : G ⧸ H) : act a (f q) = f (MulAction.toPerm a q) := by
    let t := r (MulAction.toPerm a q)
    have ht : t⁻¹ * (a * r q) ∈ H := by
      apply QuotientGroup.eq.mp
      rw [show (↑t : G ⧸ H) = _ from hr (MulAction.toPerm a q),MulAction.toPerm_apply]
      exact congrArg (a • ·) (hr q).symm
    have c : (t⁻¹ * (a * r q)) * inc z = inc z * (t⁻¹ * (a * r q)) := (comm _ ht).eq
    apply Subtype.ext
    apply Subtype.ext
    change inc (act a (act (r q) z)) = inc (act t z)
    rw [act_eq,act_eq,act_eq]
    calc
      _ = t * ((t⁻¹ * (a * r q)) * inc z) * (a * r q)⁻¹ := by group
      _ = _ := by rw [c]; group
  let p := ∏ q, f q
  refine ⟨inc p,?_,fun a => ?_⟩
  · have h1 : χ 1 = 0 := by
      have h := hc.1 1 1
      rw [mul_one] at h
      linarith
    have cpow (n : ℕ) : χ (u.val ^ n) = n * χ u.val := by
      induction n with
      | zero => simp [h1]
      | succ n ih => rw [pow_succ,hc.1,ih,Nat.cast_succ,add_mul,one_mul]
    have cf (q : G ⧸ H) : χ (inc (f q)) = N.index * χ u.val := by
      have h := hc.1 (r q) (r q)⁻¹
      rw [mul_inv_cancel,h1] at h
      unfold f
      rw [act_eq,hc.1,hc.1,show inc z = u.val ^ N.index from rfl,cpow]
      linarith
    have prod (S : Finset (G ⧸ H)) :
        χ (inc (∏ q ∈ S, f q)) = S.card * (N.index * χ u.val) := by
      induction S using Finset.induction_on with
      | empty => simp [h1]
      | @insert q S hq ih =>
        rw [Finset.prod_insert hq,map_mul,hc.1,cf,ih,Finset.card_insert_of_notMem hq,
          Nat.cast_succ,add_mul,one_mul,add_comm]
    unfold p
    rw [prod,Finset.card_univ]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (mul_ne_zero (Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero) hu)
  · have fixed : act a p = p :=
      (map_prod (act a) f Finset.univ).trans (Fintype.prod_equiv (MulAction.toPerm a)
        (fun q => act a (f q)) f (perm a))
    exact (mul_inv_eq_iff_eq_mul.mp ((act_eq a p).symm.trans (congrArg inc fixed))).symm

end Schesler
