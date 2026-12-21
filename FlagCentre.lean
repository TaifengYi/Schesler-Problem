/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeFlags
public import SigmaAction
public import GraphNecessary
public import CubeFill

@[expose] public section

/-!
# The flag stabiliser argument of Proposition 3

Keeping the actual permutation representation on the corners makes the
pointwise stabiliser a kernel. Its centre is preserved by conjugation, so
the coset product uses the original central element without taking a power.
-/

open Function
namespace Schesler.Short
noncomputable section

/-- The product of the conjugates of a central element of a normal subgroup,
one per coset, commutes with the ambient group. Its character value is
exactly the index times the original value. -/
theorem normal_coset_product {G : Type} [Group G] {χ : G → ℝ}
    (hχ : ∀ g h, χ (g * h) = χ g + χ h)
    (I : Subgroup G) [I.Normal] (hi : I.index ≠ 0)
    (u : I) (hu : ∀ h : I, Commute u h) :
    ∃ p : G, χ p = I.index * χ u.val ∧ ∀ g : G, Commute p g := by
  classical
  let : I.FiniteIndex := ⟨hi⟩
  let : Fintype (G ⧸ I) := Fintype.ofFinite _
  let Z := Subgroup.center I
  let : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a) }
  let inc : Z →* G := I.subtype.comp Z.subtype
  let z : Z := ⟨u,Subgroup.mem_center_iff.mpr fun a => (hu a).symm.eq⟩
  let act (a : G) : Z →* Z := MonoidHom.mk'
    (fun b : Z => ⟨MulAut.conjNormal a b.val,by
      change b.val ∈ Z.comap (MulAut.conjNormal (H := I) a).toMonoidHom
      rw [Subgroup.Characteristic.fixed (inferInstance : Z.Characteristic)]
      exact b.property⟩)
    (fun b c => Subtype.ext (map_mul (MulAut.conjNormal (H := I) a) b.val c.val))
  have act_eq (a : G) (b : Z) : inc (act a b) = a * inc b * a⁻¹ :=
    MulAut.conjNormal_apply a b.val
  choose r hr using (QuotientGroup.mk_surjective (s := I))
  let f (q : G ⧸ I) := act (r q) z
  have perm (a : G) (q : G ⧸ I) : act a (f q) = f (MulAction.toPerm a q) := by
    let t := r (MulAction.toPerm a q)
    have ht : t⁻¹ * (a * r q) ∈ I := by
      apply QuotientGroup.eq.mp
      rw [show (↑t : G ⧸ I) = _ from hr (MulAction.toPerm a q),MulAction.toPerm_apply]
      exact congrArg (a • ·) (hr q).symm
    have c : (t⁻¹ * (a * r q)) * inc z = inc z * (t⁻¹ * (a * r q)) :=
      ((hu ⟨_,ht⟩).symm.map I.subtype).eq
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
      have h := hχ 1 1
      rw [mul_one] at h
      linarith
    have cf (q : G ⧸ I) : χ (inc (f q)) = χ u.val := by
      have h := hχ (r q) (r q)⁻¹
      rw [mul_inv_cancel,h1] at h
      unfold f
      rw [act_eq,hχ,hχ,show inc z = u.val from rfl]
      linarith
    have prod (S : Finset (G ⧸ I)) :
        χ (inc (∏ q ∈ S, f q)) = S.card * χ u.val := by
      induction S using Finset.induction_on with
      | empty => simp [h1]
      | @insert q S hq ih =>
        rw [Finset.prod_insert hq,map_mul,hχ,cf,ih,Finset.card_insert_of_notMem hq,
          Nat.cast_succ,add_mul,one_mul,add_comm]
    unfold p
    rw [prod,Finset.card_univ,I.index_eq_card,Nat.card_eq_fintype_card]
  · have fixed : act a p = p :=
      (map_prod (act a) f Finset.univ).trans (Fintype.prod_equiv (MulAction.toPerm a)
        (fun q => act a (f q)) f (perm a))
    exact (mul_inv_eq_iff_eq_mul.mp ((act_eq a p).symm.trans (congrArg inc fixed))).symm

open Wall FlagSpace Finset
open scoped Classical
attribute [local instance high] cubeOrder

variable {H V : Type} [Group H] (L : GraphAction H V) {m n : ℕ}

/-- The stabiliser of a flag permutes the corners of its largest cube. -/
def onCorners (s : FlagCell (Faces L m) n) :
    (cubeAction L m).fixCell (n:=n) s →* Equiv.Perm ↥(s.val (Fin.last n)) := by
  let T := (cubeAction L m).fixCell (n:=n) s
  let C := s.val (Fin.last n)
  let f (g : T) (y : ↥C) : ↥C := ⟨onVertex L g.val y.val,by
    have hc : onBox L g.val C = C :=
      (carries_iff L g.val s s).mp g.property (Fin.last n)
    have hmem : onVertex L g.val y.val ∈ onBox L g.val C :=
      mem_image_of_mem _ y.property
    rwa [hc] at hmem⟩
  have inv (g : T) (y : ↥C) : f g⁻¹ (f g y) = y := by
    apply Subtype.ext
    change onVertex L g.val⁻¹ (onVertex L g.val y.val) = y.val
    rw [←onVertex_mul,inv_mul_cancel,onVertex_one]
  exact {
    toFun := fun g => ⟨f g, f g⁻¹, inv g, fun y => by simpa only [inv_inv] using inv g⁻¹ y⟩
    map_one' := Equiv.ext fun y => Subtype.ext (onVertex_one L y.val)
    map_mul' := fun g h => Equiv.ext fun y =>
      Subtype.ext (onVertex_mul L g.val h.val y.val) }

theorem corner_ker (s : FlagCell (Faces L m) n)
    (g : (cubeAction L m).fixCell (n:=n) s) :
    g ∈ (onCorners L s).ker ↔
    ∀ y ∈ s.val (Fin.last n), onVertex L g.val y = y := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h y hy => congrArg Subtype.val (Equiv.congr_fun h ⟨y,hy⟩),
    fun h => Equiv.ext fun y => Subtype.ext (h y.val y.property)⟩

/-- The corner kernel is the copy of the pointwise clique stabiliser
at a corner. The inclusion preserves the projection to the acting group. -/
theorem corner_kernel_description (s : FlagCell (Faces L m) n) :
    ∃ p ≤ m, ∃ (a : Cliques L p)
      (ι : pointFix L ⊤ a.val →* (cubeAction L m).fixCell (n:=n) s),
      Injective ι ∧ ι.range = (onCorners L s).ker ∧ ι.range.index ≠ 0 ∧
      ∀ h, (ι h).val.right = h.val := by
  obtain ⟨x,u,hu,hsize,heq⟩ := (s.property (Fin.last n) (Fin.last n)).1
  obtain ⟨a,sg,ha⟩ := enumerate L hu
  let K := pointFix L ⊤ a.val
  let T := (cubeAction L m).fixCell (n:=n) s
  have hd (h : K) : ∀ d ∈ u, L.act h.val d.1 = d.1 := by
    rw [ha]
    intro d he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact h.property.2 i
  have ht (h : K) : atVertex L x h.val ∈ T := by
    apply (carries_iff L _ s s).mpr
    intro i
    have hsub := flag_subset L s (Fin.le_last i)
    rw [heq] at hsub
    calc
      onBox L _ (s.val i) = (s.val i).image id := by
        apply image_congr
        intro y hy
        exact fixes_box L hu h.val (hd h) y (hsub hy)
      _ = _ := image_id
  let ι : K →* T := ((atVertex L x).comp K.subtype).codRestrict T ht
  have back (g : T) (hg : ∀ y ∈ s.val (Fin.last n), onVertex L g.val y = y) :
      g ∈ ι.range := by
    rw [heq] at hg
    have hdir := fixes_directions L hg
    have hr : g.val.right ∈ K := by
      refine ⟨Subgroup.mem_top _,fun i => ?_⟩
      rw [ha] at hdir
      exact hdir (a.val i,sg i) (mem_image_of_mem _ (mem_univ i))
    exact ⟨⟨g.val.right,hr⟩,Subtype.ext (atVertex_eq L (hg x (mem_box L x u)))⟩
  refine ⟨u.card,hsize,a,ι,?_,?_,finite_index_of_cube L s ι back,fun _ => rfl⟩
  · intro b c e
    exact Subtype.ext (congrArg (fun k : T => k.val.right) e)
  · ext g
    rw [corner_ker]
    refine ⟨?_,back g⟩
    rintro ⟨h,rfl⟩
    rw [heq]
    exact fixes_box L hu h.val (hd h)

/-- Choose the sign of the central element first, then transfer it via
the coset product. The resulting height is strictly positive. -/
theorem central_image_normal {J G : Type} [Group J] [Group G] {χ : G → ℝ}
    (hχ : ∀ g h, χ (g*h) = χ g + χ h) (ι : J →* G) (hi : ι.range.index ≠ 0)
    (hn : ι.range.Normal) (hz : ∃ z : J, χ (ι z) ≠ 0 ∧ ∀ g, Commute z g) :
    ∃ z : G, 0 < χ z ∧ ∀ g, Commute z g := by
  obtain ⟨z,hz,cz⟩ := hz
  have pos : ∃ v : J, 0 < χ (ι v) ∧ ∀ g, Commute v g := by
    rcases hz.lt_or_gt with neg | hp
    · refine ⟨z⁻¹,?_,fun g => (cz g).inv_left⟩
      have h1 := hχ 1 1
      have h := hχ (ι z) (ι z⁻¹)
      rw [←map_mul,mul_inv_cancel,map_one] at h
      rw [mul_one] at h1
      linarith
    · exact ⟨z,hp,cz⟩
  obtain ⟨v,hv,cv⟩ := pos
  have cr (g : ι.range) : Commute (ι.rangeRestrict v) g := by
    obtain ⟨u,rfl⟩ := ι.rangeRestrict_surjective g
    exact (cv u).map _
  obtain ⟨p,hp,cp⟩ := normal_coset_product hχ ι.range hi (ι.rangeRestrict v) cr
  refine ⟨p,?_,cp⟩
  rw [hp]
  exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) hv

/-- The connectivity statement needed by both parts of Proposition 3. -/
def CubeFilling : Prop :=
  ∀ {H V : Type} [Group H] (L : GraphAction H V) (m : ℕ),
    Fills m (Set.univ : Set (Realization (Faces L m))) Set.univ

/-- Proposition 3(1), via the geometric action criterion on the subdivision. -/
theorem graph_wreath_sufficiency (fills : CubeFilling) : GraphWreathSufficiency := by
  intro H V _ L hf m ho
  apply action_of_compression Compress.compression _ (cubeAction L m) m
    (cube_nonempty L m) (fills L m) (fun j _ => cube_orbits L ho j)
  intro j _ s
  obtain ⟨p,_,a,ι,hi,_,hfι,_⟩ := corner_kernel_description L (n:=j) (m:=m) s
  exact (typeF_finite_index ι hi hfι).mp (hf p a.val _)

/-- Proposition 3(2), using the normal corner kernel in each flag stabiliser. -/
theorem sigma_graph (fills : CubeFilling) (L : GraphAction H V) {χ : H → ℝ} {m : ℕ}
    (hf : TypeF (ProductGroup L) m) (hc : RealCharacter H χ)
    (ho : OrbitTest L ⊤ m)
    (hz : ∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t) :
    InSigma (ProductGroup L) (fun g => χ g.right) m := by
  obtain ⟨u,hu⟩ := hc.2
  apply sigma_action _ (cubeAction L m) hf ⟨fun g t => hc.1 g.right t.right,⟨1,u⟩,hu⟩
    (cube_nonempty L m) (fills L m) (fun j _ => cube_orbits L ho j)
  intro j _ s
  obtain ⟨p,hp,a,ι,_,hk,hi,he⟩ := corner_kernel_description L (n:=j) (m:=m) s
  have hn : ι.range.Normal := by
    rw [hk]
    exact (onCorners L s).normal_ker
  obtain ⟨z,hz',cz⟩ := hz p hp a
  obtain ⟨v,hv,cv⟩ := central_image_normal (χ := fun g => χ g.val.right)
    (fun g t => hc.1 g.val.right t.val.right) ι hi hn ⟨z,by rwa [he],cz⟩
  exact ⟨v,hv.ne',cv⟩

theorem central_action (fills : CubeFilling) : CentralActionInput :=
  fun _ _ _ L _ m hf hc ho _ => sigma_graph fills L (hf m) hc ho

end
end Schesler.Short
