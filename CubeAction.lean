/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeWord
public import FIndex

@[expose] public section


open Function Finset Metric SemidirectProduct
namespace Schesler.Wall
noncomputable section
open scoped Classical

variable {H V : Type} [Group H] (L : GraphAction H V) {m n : ℕ}

def onVertex (g : ProductGroup L) (x : RAAG L) := g.left * artinAction L g.right x

theorem onVertex_one (x : RAAG L) : onVertex L 1 x = x := by simp [onVertex]

theorem onVertex_mul (g h : ProductGroup L) (x : RAAG L) :
    onVertex L (g*h) x = onVertex L g (onVertex L h x) := by
  simp [onVertex,mul_assoc]

theorem onVertex_inj (g : ProductGroup L) : Injective (onVertex L g) := by
  intro x y e
  have h := congrArg (onVertex L g⁻¹) e
  rwa [←onVertex_mul,←onVertex_mul,inv_mul_cancel,onVertex_one,onVertex_one] at h

def onBox (g : ProductGroup L) (C : Finset (RAAG L)) := C.image (onVertex L g)

theorem onBox_one (C : Finset (RAAG L)) : onBox L 1 C = C := by
  simp [onBox,show onVertex L 1 = id from funext (onVertex_one L)]

theorem onBox_mul (g h : ProductGroup L) (C : Finset (RAAG L)) :
    onBox L (g*h) C = onBox L g (onBox L h C) := by
  rw [onBox,onBox,onBox,image_image]
  exact image_congr fun _ _ => onVertex_mul L g h _

def onDir (g : H) (a : V × Bool) := (L.act g a.1, a.2)

theorem onDir_inj (g : H) : Injective (onDir L g) := by
  have hi (a : V × Bool) : onDir L g⁻¹ (onDir L g a) = a := by
    simp [onDir,←L.mul,L.one]
  exact LeftInverse.injective hi

theorem compatible_image (g : H) {s : Finset (V × Bool)} (hs : Compatible L s) :
    Compatible L (s.image (onDir L g)) := by
  intro a ha b hb h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact L.preserve g _ _ (hs u hu v hv (fun e => h (congrArg _ e)))

theorem step_act (g : H) (a : V × Bool) :
    artinAction L g (step L a) = step L (onDir L g a) := by
  change permute L g (step L a) = _
  simp only [step,onDir]
  by_cases h : a.2 = true <;> simp [perm_letter,h]

theorem word_act (g : H) {s : Finset (V × Bool)} (hs : Compatible L s) :
    artinAction L g (word L s) = word L (s.image (onDir L g)) := by
  induction s using Finset.induction_on with
  | empty => simp [word]
  | @insert a s ha ih =>
    have him := compatible_image L g hs
    rw [image_insert] at him
    have hn : onDir L g a ∉ s.image (onDir L g) := by
      simpa only [mem_image_of_mem,mem_image, (onDir_inj L g).eq_iff, exists_eq_right] using ha
    have hsub : Compatible L s := fun x hx y hy => hs x (mem_insert_of_mem hx)
      y (mem_insert_of_mem hy)
    rw [word_insert L hs ha,image_insert,word_insert L him hn,map_mul,step_act,ih hsub]

theorem box_act (g : ProductGroup L) (x : RAAG L)
    {s : Finset (V × Bool)} (hs : Compatible L s) :
    onBox L g (box L x s) =
      box L (onVertex L g x) (s.image (onDir L g.right)) := by
  rw [onBox,box,box,image_image,powerset_image,image_image]
  apply image_congr
  intro t ht
  have hst := mem_powerset.mp ht
  have h : Compatible L t := fun a ha b hb => hs a (hst ha) b (hst hb)
  simp only [comp_apply,onVertex,map_mul,word_act L _ h,mul_assoc]

theorem isBox_act (g : ProductGroup L) {C : Finset (RAAG L)} (h : IsBox L m C) :
    IsBox L m (onBox L g C) := by
  obtain ⟨x,s,hs,hc,rfl⟩ := h
  exact ⟨_,_,compatible_image L g.right hs,
    (card_image_le.trans hc),box_act L g x hs⟩

theorem faces_act (m : ℕ) (g : ProductGroup L) (C D : Finset (RAAG L))
    (h : Faces L m C D) : Faces L m (onBox L g C) (onBox L g D) :=
  ⟨isBox_act L g h.1,isBox_act L g h.2.1,
    h.2.2.imp image_subset_image image_subset_image⟩

/-- Order by cardinality, breaking ties arbitrarily. All chains have
strictly increasing cardinalities, so the tie breaker never affects a chart. -/
@[instance_reducible] def cubeOrder : LinearOrder (Finset (RAAG L)) :=
  let _ : LinearOrder (Finset (RAAG L)) := linearOrderOfSTO WellOrderingRel
  LinearOrder.lift' (fun s : Finset (RAAG L) => toLex (s.card,s))
    (fun _ _ e => congrArg Prod.snd (toLex.injective e))

attribute [local instance high] cubeOrder

theorem cardinal_order {C D : Finset (RAAG L)} (h : C.card < D.card) : @LT.lt _ (cubeOrder L).toLT C D := by
  let O : LinearOrder (Finset (RAAG L)) := linearOrderOfSTO WellOrderingRel
  exact (@Prod.Lex.toLex_lt_toLex ℕ _ _ O.toLT (C.card,C) (D.card,D)).mpr (Or.inl h)

theorem flag_subset (s : FlagCell (Faces L m) n) {i j} (h : i ≤ j) :
    s.val i ⊆ s.val j := by
  rcases (s.property i j).2.2 with he|he
  · exact he
  by_contra hn
  have hh := cardinal_order L (C:=s.val j) (D:=s.val i) (card_lt_card ⟨he,hn⟩)
  exact ((@OrderEmbedding.lt_iff_lt _ _ _ (cubeOrder L).toPreorder s.val j i).mp hh).not_ge h

theorem flag_card (s : FlagCell (Faces L m) n) {i j} (h : i < j) :
    (s.val i).card < (s.val j).card := by
  have hsub := flag_subset L s h.le
  exact card_lt_card ⟨hsub,fun k => (h.ne <| s.val.injective ·) (Subset.antisymm hsub k)⟩

def sendFlag (g : ProductGroup L) (s : FlagCell (Faces L m) n) :
    FlagCell (Faces L m) n := by
  let f i := onBox L g (s.val i)
  have h : @StrictMono _ _ _ (cubeOrder L).toPreorder f := by
    intro i j hij
    apply cardinal_order L
    simp only [f,onBox,card_image_of_injective _ (onVertex_inj L g)]
    exact flag_card L s hij
  exact ⟨@OrderEmbedding.ofStrictMono _ _ _ (cubeOrder L).toPreorder _ h,fun i j => faces_act L m g _ _ (s.property i j)⟩

open FlagSpace

def cubeAction (m : ℕ) : ChartAction (ProductGroup L) (complex (Faces L m)) where
  run g := relabel _ (faces_act L m g)
  unit x := FlagSpace.ext fun f => congrArg x.eval
    (funext fun C => congrArg f (onBox_one L C))
  mul g h x := FlagSpace.ext fun f => congrArg x.eval
    (funext fun C => congrArg f (onBox_mul L g h C))
  cont _ := relabel_continuous _ _
  cellular g _ s := ⟨sendFlag L g s,transport_disk _ _ (onBox L g) _ (fun _ _ => rfl)
    (fun _ => rfl)⟩

theorem carries_iff (g : ProductGroup L) (s t : FlagCell (Faces L m) n) :
    (∀ x ∈ closedBall 0 1, (cubeAction L m).run g (disk s x) = disk t x) ↔
    ∀ i, onBox L g (s.val i) = t.val i := by
  have hh := transport_disk s (sendFlag L g s) (onBox L g) ((cubeAction L m).run g)
    (fun _ _ => rfl) (fun _ => rfl)
  refine ⟨fun he => ?_,fun h => transport_disk _ _ (onBox L g) _ (fun _ _ => rfl) h⟩
  have h0 : (0 : Fin n → ℝ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have e := (hh 0 h0).symm.trans (he 0 h0)
  have hs := congrArg supp e
  have hlt : ‖(0 : Fin n → ℝ)‖ < 1 := by simp
  rw [supp_disk _ hlt,supp_disk _ hlt] at hs
  have hs' : Sigma.mk n (sendFlag L g s) = Sigma.mk n t := face_injective hs
  have ht : sendFlag L g s = t := eq_of_heq (Sigma.mk.inj_iff.mp hs').2
  exact fun i => congrArg (fun u : FlagCell (Faces L m) n => u.val i) ht

theorem enumerate {u : Finset (V × Bool)} (hu : Compatible L u) :
    ∃ (a : Cliques L u.card) (sg : Fin u.card → Bool),
      u = univ.image (fun i => (a.val i,sg i)) := by
  let f (i : Fin u.card) := (u.equivFin.symm i).val
  have h (i j) (hne : i ≠ j) : L.edge (f i).1 (f j).1 :=
    hu _ (u.equivFin.symm i).property _ (u.equivFin.symm j).property
      (fun e => hne (u.equivFin.symm.injective (Subtype.ext e)))
  refine ⟨⟨fun i => (f i).1,h⟩,fun i => (f i).2,?_⟩
  ext a
  constructor
  · intro ha
    exact mem_image.mpr ⟨u.equivFin ⟨a,ha⟩,mem_univ _,by simp [f]⟩
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (u.equivFin.symm i).property

/-- Every flag carries into the finite collection of subfaces of signed
representative cubes based at the identity vertex. -/
theorem cube_orbits (h : OrbitTest L ⊤ m) (n : ℕ) : (cubeAction L m).finiteOrbits n := by
  choose I hi rep code he using fun p : Fin (m+1) => orbitReps (h p.val (Nat.le_of_lt_succ p.isLt))
  let _ (p) : Finite (I p) := hi p
  let C (p : Fin (m+1)) (j : I p) (sg : Fin p.val → Bool) :=
    box L 1 (univ.image (fun i => ((rep p j).val i, sg i)))
  let B : Set (Finset (RAAG L)) := ⋃ p, ⋃ j, ⋃ sg, (↑(C p j sg).powerset : Set (Finset (RAAG L)))
  have hB : B.Finite := Set.finite_iUnion fun p => Set.finite_iUnion fun j =>
    Set.finite_iUnion fun sg => Finset.finite_toSet _
  have hn (s : FlagCell (Faces L m) n) :
      ∃ b : ProductGroup L, ∀ i, onBox L b (s.val i) ∈ B := by
    obtain ⟨x,u,hu,hsize,heq⟩ := (s.property (Fin.last n) (Fin.last n)).1
    obtain ⟨a,sg,ha⟩ := enumerate L hu
    let p : Fin (m+1) := ⟨u.card,Nat.lt_succ_of_le hsize⟩
    obtain ⟨g,_,hg⟩ := he p a
    let b : ProductGroup L := ⟨(artinAction L g⁻¹ x)⁻¹,g⁻¹⟩
    have hb : onVertex L b x = 1 := inv_mul_cancel _
    have hd : u.image (onDir L g⁻¹) = univ.image (fun i => ((rep p (code p a)).val i,sg i)) := by
      calc
        _ = (univ.image (fun i => (a.val i,sg i))).image (onDir L g⁻¹) := congrArg _ ha
        _ = _ := by
          rw [image_image]
          apply image_congr
          intro i _
          simp only [comp_apply,onDir,←hg i,←L.mul,inv_mul_cancel,L.one]
    have htop : onBox L b (s.val (Fin.last n)) = C p (code p a) sg := by
      rw [heq,box_act L b x hu,hb]
      exact congrArg (box L 1) hd
    refine ⟨b,fun i => Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨code p a,
      Set.mem_iUnion.mpr ⟨sg,mem_powerset.mpr ?_⟩⟩⟩⟩
    rw [←htop]
    exact image_subset_image (flag_subset L s (Fin.le_last i))
  choose b hb using hn
  let _ := hB.fintype
  let e := Fintype.equivFin (Fin (n+1) → ↥B)
  refine ⟨_,fun s => e (fun i => ⟨_,hb s i⟩),?_⟩
  intro s t hst
  refine ⟨(b t)⁻¹ * b s,(carries_iff L _ s t).mpr (fun i => ?_)⟩
  have hi : onBox L (b s) (s.val i) = onBox L (b t) (t.val i) :=
    congrArg Subtype.val (congrFun (e.injective hst) i)
  rw [onBox_mul,hi,←onBox_mul,inv_mul_cancel,onBox_one]

end
end Schesler.Wall
