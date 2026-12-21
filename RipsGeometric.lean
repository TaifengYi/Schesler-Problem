/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsMap
public import RipsColor
public import RipsDiagram
public import RipsParam
public import ControlledFlag
public import CoarseLabel

@[expose] public section


open Function Topology Set

namespace Schesler.Rips
noncomputable section
open FlagSpace
attribute [local instance high] colorOrder

variable {G Y : Type} [Group G] [TopologicalSpace Y] {m k : ℕ}
    {cw : CWComplex (univ : Set Y)} {r : G → Y → Y}
    {h : Y → ℝ} {χ : G → ℝ} {S : Set G}

omit [TopologicalSpace Y] in
/-- After any bounded loss of height, a single right translation returns
the labels to the monoid. In the trivial character case no shift is needed. -/
private theorem shift_label (M : Submonoid G) (mem : ∀ g, g ∈ M ↔ 0 ≤ χ g)
    (hc : ∀ g w, χ (g*w) = χ g + χ w)
    (u b : ℝ) (l : Y → G) (hb : ∀ x, |χ (l x) - h x| ≤ b) :
    ∃ (z : G) (q : Y → M), ∀ y, u ≤ h y → (q y).val = l y * z := by
  classical
  have ex : ∃ z : G, ∀ y, u ≤ h y → l y * z ∈ M := by
    by_cases c : ∃ g, 0 < χ g
    · obtain ⟨g,hg⟩ := c
      have hp (N : ℕ) : χ (g^N) = N * χ g := by
        induction N with
        | zero =>
          have e := hc 1 1
          rw [one_mul] at e
          rw [pow_zero,Nat.cast_zero,zero_mul]
          linarith
        | succ n ih => rw [pow_succ,hc,ih,Nat.cast_succ,add_mul,one_mul]
      obtain ⟨n,hn⟩ := exists_nat_gt ((b-u)/χ g)
      refine ⟨g^n,fun y hy => (mem _).mpr ?_⟩
      rw [hc,hp]
      linarith [(div_lt_iff₀ hg).mp hn,(abs_le.mp (hb y)).1]
    · refine ⟨1,fun y _ => (mem _).mpr ?_⟩
      have e := hc (l y) (l y)⁻¹
      rw [mul_inv_cancel] at e
      rw [mul_one]
      have h1 := (mem 1).mp M.one_mem
      have hi : χ (l y)⁻¹ ≤ 0 := le_of_not_gt fun e => c ⟨_,e⟩
      linarith
  obtain ⟨z,hz⟩ := ex
  refine ⟨z,fun y => if h' : u ≤ h y then ⟨l y * z,hz y h'⟩ else 1,?_⟩
  intro y hy
  simp only [dite_eq_left hy]

private theorem contracted_labels [T2Space Y]
    (M : Submonoid G) (mem : ∀ g, g ∈ M ↔ 0 ≤ χ g)
    (hc : ∀ g w, χ (g*w) = χ g + χ w) (hr : FiniteCellAction G cw r)
    (hd : ∀ i > m, IsEmpty (cw.cell i))
    (ny : Nonempty Y) (fy : Fills m (univ : Set Y) univ)
    (ch : Continuous h) (eh : ∀ g y, h (r g y) = χ g + h y)
    (hs : ∀ t, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y}) (fs : S.Finite) :
    ∃ (q : Y → M) (U : Y → Set Y) (D T : Set G) (y : Y)
      (F : unitInterval × Realization (ColorRel (k:=k) S) → Y),
      (∀ y, IsOpen (U y)) ∧ (∀ y, y ∈ U y) ∧ D.Finite ∧ T.Finite ∧
      ContinuousOn F (univ ×ˢ {x | (supp x).card ≤ m}) ∧
      (∀ x, (supp x).card ≤ m → F (1,x) = y) ∧
      (∀ x, (supp x).card ≤ m → (∀ v ∈ supp x, v.val ∈ M) →
        ∀ v ∈ supp x, v.val⁻¹ * (q (F (0,x))).val ∈ T) ∧
      ∀ a x a' x', (supp x).card ≤ m → (∀ v ∈ supp x, v.val ∈ M) →
        (supp x').card ≤ m → (∀ v ∈ supp x', v.val ∈ M) →
        (∃ y, F (a,x) ∈ U y ∧ F (a',x') ∈ U y) →
        Bounded M D (q (F (a,x))) (q (F (a',x'))) := by
  obtain ⟨l,U,B,b,el,oU,mU,fB,near,_,hb,fl⟩ := hr.coarse_label hd ch eh
  obtain ⟨s,hs',es⟩ := color_action (k:=k) S fs
  obtain ⟨f,T,fT,cf,disp⟩ := realize hs' es r hr.1 hr.2.1 hr.2.2.1 ny fy l el fl
  obtain ⟨a,ha⟩ := (fT.image χ).bddBelow
  let y := Classical.choice ny
  let t := min (a-b) (h y)
  have low (x) (hx : (supp x).card ≤ m) (px : ∀ v ∈ supp x, v.val ∈ M) :
      t ≤ h (f x) := by
    obtain ⟨v,hv⟩ := support_ne x
    have p := (mem _).mp (px v hv)
    have e : a ≤ χ (v.val⁻¹ * l (f x)) := ha ⟨_,disp x hx.step v hv,rfl⟩
    have eq := hc v.val (v.val⁻¹ * l (f x))
    rw [mul_inv_cancel_left] at eq
    exact (min_le_left _ _).trans (by linarith [(abs_le.mp (hb (f x))).2])
  obtain ⟨u,F,_,cF,eF,hF⟩ := FlagSpace.controlled_homotopy (fun v => v.val ∈ M)
    (cf.mono (fun _ hx => Nat.le.step hx)) low y (min_le_right _ _) fy hs
  obtain ⟨z,q,eq⟩ := shift_label M mem hc u b l hb
  refine ⟨q,U,_,_,y,F,oU,mU,fB.image (fun w => z⁻¹ * w * z),
    fT.image (fun w => w * z),cF,fun x hx => (eF x hx).2,?_,?_⟩
  · intro x hx px v hv
    rw [eq _ (hF 0 x hx px),(eF x hx).1,←mul_assoc]
    exact ⟨_,disp x hx.step v hv,rfl⟩
  · rintro a x a' x' hx px hx' px' ⟨y,hy,hy'⟩
    unfold Bounded
    rw [eq _ (hF a x hx px),eq _ (hF a' x' hx' px')]
    refine ⟨_,near y _ hy _ hy',?_⟩
    simp only [mul_inv_rev,mul_assoc]

/-- A single finite set of allowed displacements works for all finite
parameter spaces. The mesh can depend on the finite diagram, since
it is obtained by applying the Lebesgue number lemma on that diagram. -/
theorem geometric [T2Space Y] (M : Submonoid G) (mem : ∀ g, g ∈ M ↔ 0 ≤ χ g)
    (hc : ∀ g w, χ (g*w) = χ g + χ w) (hr : FiniteCellAction G cw r)
    (hd : ∀ i > m, IsEmpty (cw.cell i))
    (ny : Nonempty Y) (fy : Fills m (univ : Set Y) univ)
    (ch : Continuous h) (eh : ∀ g y, h (r g y) = χ g + h y)
    (hs : ∀ t, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y})
    (S : Set G) (fs : S.Finite) : ∃ T : Set G, T.Finite ∧ Diagram M S T m := by
  obtain ⟨k,w,ew,hw⟩ := coloring S fs
  obtain ⟨q,U,D,T,y,F,oU,mU,fD,fT,cF,eF,disp,near⟩ :=
    contracted_labels (k:=k) M mem hc hr hd ny fy ch eh hs fs
  let B := (fun p : G × G => p.1 * p.2) '' (S ×ˢ T)
  have fb : B.Finite := (fs.prod fT).image _
  refine ⟨D ∪ (B ∪ Inv.inv '' B),fD.union (fb.union (fb.image _)),?_⟩
  intro I _ a E
  obtain ⟨p,cp,hp⟩ := param (m:=m) (E:=E) (fun i => w (a i).val)
    (fun i j => hw _ _) ⟨w 1⟩
  have good (x) (hx : x ∈ Region E m) :
      (supp (p x)).card ≤ m ∧ ∀ v ∈ supp (p x), v.val ∈ M := by
    obtain ⟨l,hl,sl,hx⟩ := hx
    obtain ⟨size,sup⟩ := hp l hl sl x hx
    refine ⟨size,fun v hv => ?_⟩
    obtain ⟨i,_,rfl⟩ := sup v hv
    rw [ew]
    exact (a i).property
  let H (z : unitInterval × (I → ℝ)) := F (z.1,p z.2)
  have cH : ContinuousOn H (univ ×ˢ Region E m) :=
    cF.comp (continuous_fst.continuousOn.prodMk (cp.comp continuous_snd.continuousOn
      (fun _ hx => hx.2))) (fun x hx => ⟨mem_univ _,(good _ hx.2).1⟩)
  obtain ⟨ε,pos,close⟩ := leb cH U oU mU
  refine ⟨q ∘ H,ε,q y,pos,?_,?_,?_⟩
  · intro x hx
    exact congrArg q (eF _ (good _ hx).1)
  · intro x hx z hz hd
    exact Or.inl (near _ _ _ _ (good _ hx.2).1 (good _ hx.2).2
      (good _ hz.2).1 (good _ hz.2).2 (close x hx z hz hd))
  · intro l hl sl x hx i hi
    obtain ⟨v,hv⟩ := support_ne (p x)
    obtain ⟨j,hj,rfl⟩ := (hp l hl sl x hx).2 v hv
    obtain ⟨low,mem⟩ := good x ⟨l,hl,sl,hx⟩
    have edge := disp _ low mem _ hv
    rw [ew] at edge
    have left : (a i).val⁻¹ * (q (H (0,x))).val ∈ B := by
      refine ⟨(_, _),⟨sl i hi j hj,edge⟩,?_⟩
      change (a i).val⁻¹ * (a j).val * ((a j).val⁻¹ * (q (H (0,x))).val) = _
      rw [mul_assoc,mul_inv_cancel_left]
    refine ⟨Or.inr (Or.inl left),Or.inr (Or.inr ⟨_,left,?_⟩)⟩
    rw [mul_inv_rev,inv_inv]
    rfl

end
end Schesler.Rips
