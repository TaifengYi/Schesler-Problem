/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaIndex

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler
noncomputable section
namespace GeometricOne

variable {K Y : Type} [Group K] [TopologicalSpace Y]
    {cw : CWComplex (univ : Set Y)} {r : K → Y → Y}
    {χ : K → ℝ} {h : Y → ℝ} {m : ℕ}

def ep (t : ℝ) (ht : |t| = 1) : Prism.Rim 1 :=
  ⟨fun _ => t,mem_sphere_zero_iff_norm.mpr (by
    have he : ‖(fun _ : Fin 1 => t)‖ = ‖t‖ := by
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr fun _ => le_rfl
      · exact norm_le_pi_norm (fun _ : Fin 1 => t) 0
    rw [he,Real.norm_eq_abs,ht])⟩

private theorem rim_cases (x : Prism.Rim 1) : x.val 0 = -1 ∨ x.val 0 = 1 := by
  have hn : ‖x.val‖ = ‖x.val 0‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
      (norm_le_pi_norm _ _)
    rw [Subsingleton.elim i (0 : Fin 1)]
  rw [mem_sphere_zero_iff_norm.mp x.property,Real.norm_eq_abs] at hn
  exact ((abs_eq zero_le_one).mp hn.symm).symm

theorem rim_paste {X : Type} [TopologicalSpace X] (a b : X → Y)
    (ca : Continuous a) (cb : Continuous b) :
    Continuous (fun p : X × Prism.Rim 1 => if p.2.val 0 = -1 then a p.1 else b p.1) := by
  let A := {p : X × Prism.Rim 1 | p.2.val 0 = -1}
  let B := {p : X × Prism.Rim 1 | p.2.val 0 = 1}
  have c : Continuous (fun p : X × Prism.Rim 1 => p.2.val 0) :=
    (continuous_apply 0).comp (continuous_subtypeVal.comp continuous_snd)
  have ha : IsClosed A := isClosed_eq c continuous_const
  have hb : IsClosed B := isClosed_eq c continuous_const
  apply continuousOn_univ.mp
  rw [show (univ : Set (X × Prism.Rim 1)) = A ∪ B from
    (Set.eq_univ_of_forall (fun p => rim_cases p.2)).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ ha hb
  · exact (ca.comp continuous_fst).continuousOn.congr fun _ he => ite_eq_left he
  · exact (cb.comp continuous_fst).continuousOn.congr fun p hp =>
      ite_eq_right (show p.2.val 0 ≠ -1 from
        (show p.2.val 0 = 1 from hp).trans_ne (by norm_num))

/-- The degree-one filling condition joins every pair in the starting set
by a path in the target set. -/
theorem path_of_fills {V W : Set Y} (hm : 0 < m) (hf : Fills m V W)
    {x y : Y} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ p : Path x y, ∀ t, p t ∈ W := by
  let a := ep (-1) (by norm_num)
  let b := ep 1 (by norm_num)
  let f (q : Prism.Rim 1) := if q.val 0 = -1 then x else y
  have cf : Continuous f :=
    (rim_paste (fun _ : Unit => x) (fun _ => y) continuous_const continuous_const).comp
      (continuous_const (y := ()) |>.prodMk continuous_id)
  obtain ⟨z,H,cH,h0,h1,hw⟩ := hf 0 hm f cf (fun q => by unfold f;split <;> assumption)
  let p (q : Prism.Rim 1) : Path (f q) z :=
    ⟨⟨fun t => H (t,q),cH.comp (continuous_id.prodMk continuous_const)⟩,h0 q,h1 q⟩
  have fa : f a = x := ite_eq_left rfl
  have fb : f b = y := ite_eq_right (show (1 : ℝ) ≠ -1 by norm_num)
  refine ⟨((p a).trans (p b).symm).cast fa.symm fb.symm,fun t => ?_⟩
  rw [Path.cast_coe,Path.trans_apply]
  split
  · exact hw _
  · exact hw _

/-- The converse only needs paths to a common endpoint. -/
theorem fills_of_paths {V W : Set Y}
    (hp : ∀ x ∈ V, ∀ y ∈ V, ∃ p : Path x y, ∀ t, p t ∈ W) : Fills 1 V W := by
  intro k hk
  have : k = 0 := by omega
  subst k
  intro f _ hf
  let a := ep (-1) (by norm_num)
  let b := ep 1 (by norm_num)
  obtain ⟨p,hp⟩ := hp _ (hf a) _ (hf b)
  let F (q : unitInterval × Prism.Rim 1) := if q.2.val 0 = -1 then p q.1 else f b
  refine ⟨f b,F,rim_paste p (fun _ => f b) p.continuous continuous_const,?_,?_,?_⟩
  · intro x
    rcases rim_cases x with e|e
    · have : x = a := Subtype.ext (funext fun i => by rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0];exact e)
      subst x
      exact (ite_eq_left rfl).trans p.source
    · have : x = b := Subtype.ext (funext fun i => by rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0];exact e)
      subst x
      exact ite_eq_right (show (1 : ℝ) ≠ -1 by norm_num)
  · intro x
    unfold F
    split
    · exact p.target
    · rfl
  · intro q
    unfold F
    split
    · exact hp _
    · exact p.target ▸ hp 1

variable [T2Space Y]

/-- Read finite Cayley connectivity from a path cover by translates of a
compact subset. The submonoid need only contain one of g and g⁻¹ for each g. -/
theorem cayley_of_paths {M : Type} [Monoid M] (ι : M →* K) (inj : Injective ι)
    (orient : ∀ g, (∃ a, ι a = g) ∨ ∃ a, ι a = g⁻¹)
    (hr : FiniteCellAction K cw r) (C : Set Y) (hC : IsCompact C)
    (x : Y) (hx : x ∈ C)
    (hp : ∀ g : M, ∃ p : Path x (r (ι g) x),
      ∀ t, ∃ a : M, ∃ y ∈ C, r (ι a) y = p t) :
    ∃ S : Set M, S.Finite ∧
      ∀ P : M → Prop, P 1 → (∀ g s, s ∈ S → (P g ↔ P (g*s))) → ∀ g, P g := by
  classical
  let S := {s : M | ∃ y ∈ C, r (ι s) y ∈ C}
  have fin : S.Finite := (hr.2.2.2.2.1 C hC).preimage inj.injOn
  refine ⟨S,fin,fun P h1 step g => ?_⟩
  obtain ⟨p,hp⟩ := hp g
  let L := C ∪ Set.range p
  have hL : IsCompact L := hC.union (isCompact_range p.continuous)
  let D := {s : M | ∃ y ∈ L, r (ι s) y ∈ L}
  have fd : D.Finite := (hr.2.2.2.2.1 L hL).preimage inj.injOn
  let T (Q : M → Prop) := ⋃ s ∈ D ∩ {a | Q a}, r (ι s) '' C
  have cl (Q) : IsClosed (T Q) := (fd.inter_of_left _).isClosed_biUnion fun _ _ =>
    (hC.image (hr.2.2.1 _)).isClosed
  have sub : range p ⊆ T P ∪ T (fun a => ¬ P a) := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨a,y,hy,e⟩ := hp t
    have ha : a ∈ D := ⟨y,Or.inl hy,Or.inr ⟨t,e.symm⟩⟩
    by_cases h : P a
    · exact Or.inl (mem_iUnion₂.mpr ⟨a,⟨ha,h⟩,y,hy,e⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨a,⟨ha,h⟩,y,hy,e⟩)
  have src : (range p ∩ T P).Nonempty := by
    have e : r (ι 1) x = x := by rw [map_one,hr.1]
    have ha : (1 : M) ∈ D := ⟨x,Or.inl hx,Or.inl (e.symm ▸ hx)⟩
    exact ⟨x,⟨0,p.source⟩,mem_iUnion₂.mpr ⟨1,⟨ha,h1⟩,x,hx,e⟩⟩
  by_contra no
  have tgt : (range p ∩ T (fun a => ¬ P a)).Nonempty := by
    have ha : g ∈ D := ⟨x,Or.inl hx,Or.inr ⟨1,p.target⟩⟩
    exact ⟨_,⟨1,p.target⟩,mem_iUnion₂.mpr ⟨g,⟨ha,no⟩,x,hx,rfl⟩⟩
  obtain ⟨w,_,u,v⟩ := isPreconnected_closed_iff.mp (isPreconnected_range p.continuous)
    _ _ (cl _) (cl _) sub src tgt
  obtain ⟨a,ha,y,hy,ey⟩ := mem_iUnion₂.mp u
  obtain ⟨b,hb,z,hz,ez⟩ := mem_iUnion₂.mp v
  have next (a b : M) (y z : Y) (hy : y ∈ C) (hz : z ∈ C)
      (e : r (ι a) y = r (ι b) z) (d : M) (hd : ι d = (ι a)⁻¹ * ι b) : P a ↔ P b := by
    have hs : d ∈ S := by
      refine ⟨z,hz,?_⟩
      rw [hd,hr.2.1,← e,← hr.2.1,inv_mul_cancel,hr.1]
      exact hy
    have he : a*d = b := inj (by rw [map_mul,hd,mul_inv_cancel_left])
    exact he ▸ step a d hs
  apply hb.2
  rcases orient ((ι a)⁻¹ * ι b) with ⟨d,hd⟩|⟨d,hd⟩
  · exact (next a b y z hy hz (ey.trans ez.symm) d hd).mp ha.2
  · rw [mul_inv_rev,inv_inv] at hd
    exact (next b a z y hz hy (ez.trans ey.symm) d hd).mpr ha.2

open Resolution

theorem char_zero (hc : RealCharacter K χ) : χ 1 = 0 := by
  have e := hc.1 1 1
  rw [one_mul] at e
  linarith

theorem char_inv (hc : RealCharacter K χ) (g : K) : χ g⁻¹ = -χ g := by
  have e := hc.1 g g⁻¹
  rw [mul_inv_cancel,char_zero hc] at e
  linarith

theorem char_large (hc : RealCharacter K χ) (t : ℝ) : ∃ g, t ≤ χ g := by
  have ex : ∃ g, 0 < χ g := by
    obtain ⟨g,hg⟩ := hc.2
    rcases ne_iff_lt_or_gt.mp hg with neg|pos
    · exact ⟨g⁻¹, by rw [char_inv hc];linarith⟩
    exact ⟨g,pos⟩
  obtain ⟨g,hg⟩ := ex
  have hp (n : ℕ) : χ (g^n) = (n : ℝ) * χ g := by
    induction n with
    | zero => rw [pow_zero,char_zero hc,Nat.cast_zero,zero_mul]
    | succ n ih => rw [pow_succ,hc.1,ih,Nat.cast_succ,add_mul,one_mul]
  obtain ⟨n,hn⟩ := exists_nat_gt (t / χ g)
  exact ⟨g^n,by rw [hp];exact ((div_lt_iff₀ hg).mp hn).le⟩

end GeometricOne

open GeometricOne Resolution

variable {K : Type} [Group K] {χ : K → ℝ} {m : ℕ}

/-- A finite one-skeleton in a classifying space gives a finite Cayley
generating set, with no assumptions on higher cells or on the coefficients. -/
theorem TypeF.fp_one (hm : 0 < m) (ht : TypeF K m) (R : Type) [CommRing R] :
    TypeFP K R 1 := by
  obtain ⟨Y,tY,t2,cw,r,⟨x⟩,hd,hf,hr⟩ := ht.finiteSigmaModel
  obtain ⟨C,hC,reps⟩ := hr.compact_reps hd
  obtain ⟨S,fin,paths⟩ := cayley_of_paths (MonoidHom.id K) injective_id
    (fun g => Or.inl ⟨g,rfl⟩) hr (insert x C) (hC.insert x) x (mem_insert _ _) (fun g => by
      obtain ⟨p,_⟩ := path_of_fills hm hf (mem_univ x) (mem_univ (r g x))
      refine ⟨p,fun t => ?_⟩
      obtain ⟨a,y,hy,e⟩ := reps (p t)
      exact ⟨a,y,mem_insert_of_mem x hy,e⟩)
  exact fp_one_of_cayley K R S fin paths

theorem TypeF.fg (hm : 0 < m) (ht : TypeF K m) : Group.FG K :=
  fg_of_fp_one K ℤ (ht.fp_one hm ℤ)

/-- Geometric Sigma in any positive degree implies homological Sigma in
degree one. Translate the compact set of representatives low enough so that
its nonnegative translates cover every point of a controlled path. -/
theorem InSigma.hom_one (hs : InSigma K χ m) (hm : 0 < m)
    (R : Type) [CommRing R] : HomSigma K R χ 1 := by
  obtain ⟨hc,h⟩ := hs
  rcases h with e|⟨Y,tY,t2,cw,r,h,⟨x⟩,hd,_,hr,ch,eh,ctl⟩
  · exact (hm.ne' e).elim
  obtain ⟨C,hC,reps⟩ := hr.compact_reps hd
  obtain ⟨b,hb⟩ := (hC.image ch).bddAbove
  obtain ⟨u,_,hu⟩ := ctl (h x)
  obtain ⟨z,hz⟩ := char_large hc (b-u)
  let D := insert x (r z⁻¹ '' C)
  have hD : IsCompact D := (hC.image (hr.2.2.1 _)).insert x
  let M := nonnegative χ hc
  have ori (g : K) : (∃ a, M.subtype a = g) ∨ ∃ a, M.subtype a = g⁻¹ := by
    rcases le_total 0 (χ g) with hp|hn
    · exact Or.inl ⟨⟨g,hp⟩,rfl⟩
    exact Or.inr ⟨⟨g⁻¹,show 0 ≤ χ g⁻¹ by rw [char_inv hc];linarith⟩,rfl⟩
  obtain ⟨S,fin,paths⟩ := cayley_of_paths M.subtype Subtype.val_injective ori hr D hD x
    (mem_insert _ _) (fun g => by
      have hpos : 0 ≤ χ g.val := g.property
      have mem : h x ≤ h (r g.val x) := by rw [eh];linarith
      obtain ⟨p,hp⟩ := path_of_fills hm hu (show h x ≤ h x from le_rfl) mem
      refine ⟨p,fun t => ?_⟩
      obtain ⟨a,y,hy,e⟩ := reps (p t)
      have ha : 0 ≤ χ (a*z) := by
        have low : u ≤ h (p t) := hp t
        rw [← e,eh] at low
        have high : h y ≤ b := hb ⟨y,hy,rfl⟩
        rw [hc.1]
        linarith
      refine ⟨⟨a*z,ha⟩,r z⁻¹ y,mem_insert_of_mem x ⟨y,hy,rfl⟩,?_⟩
      change r (a*z) (r z⁻¹ y) = p t
      rw [← hr.2.1,mul_inv_cancel_right,e])
  exact ⟨hc,fp_one_of_cayley M R S fin paths⟩

namespace GeometricOne

variable {Y : Type} [TopologicalSpace Y] {cw : CWComplex (univ : Set Y)} {r : K → Y → Y}
    {h : Y → ℝ}

def Reach (h : Y → ℝ) (u : ℝ) (x y : Y) : Prop :=
  ∃ p : Path x y, ∀ t, u ≤ h (p t)

theorem Reach.symm {x y : Y} {u : ℝ} (p : Reach h u x y) : Reach h u y x := by
  obtain ⟨p,hp⟩ := p
  exact ⟨p.symm,fun t => hp (unitInterval.symm t)⟩

theorem Reach.trans {x y z : Y} {u : ℝ} (p : Reach h u x y) (q : Reach h u y z) :
    Reach h u x z := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  refine ⟨p.trans q, fun t => ?_⟩
  rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

theorem Reach.mono {x y : Y} {u v : ℝ} (p : Reach h u x y) (le : v ≤ u) : Reach h v x y := by
  obtain ⟨p,hp⟩ := p
  exact ⟨p,fun t => le.trans (hp t)⟩

theorem Reach.translate {x y : Y} {u : ℝ} (p : Reach h u x y)
    (hr : FiniteCellAction K cw r) (eh : ∀ g y, h (r g y) = χ g + h y) (g : K) :
    Reach h (χ g + u) (r g x) (r g y) := by
  obtain ⟨p,hp⟩ := p
  exact ⟨p.map (hr.2.2.1 g),fun t => (add_le_add_right (hp t) (χ g)).trans_eq (eh g _).symm⟩

/-- Uniform path control from the basepoint to the orbit of its nonnegative
monoid, obtained from a finite set of Cayley edges. -/
theorem positive_paths (hc : RealCharacter K χ) (hr : FiniteCellAction K cw r)
    (fy : Fills 1 (univ : Set Y) univ) (ch : Continuous h)
    (eh : ∀ g y, h (r g y) = χ g + h y) (x : Y)
    (R : Type) [CommRing R] [Nontrivial R] (fp : TypeFP (nonnegative χ hc) R 1) :
    ∃ b : ℝ, ∀ g : K, 0 ≤ χ g → Reach h b x (r g x) := by
  let M := nonnegative χ hc
  obtain ⟨S,fin,conn⟩ := cayley_of_fp_one M R fp
  let _ := fin.fintype
  choose p _ using fun s : S =>
    path_of_fills (Nat.zero_lt_succ 0) fy (mem_univ x) (mem_univ (r s.val.val x))
  have hC : IsCompact (⋃ s : S, range (p s)) := isCompact_iUnion fun s => isCompact_range (p s).continuous
  obtain ⟨b,hb⟩ := (hC.image ch).bddBelow
  let u := min b (h x)
  have step (g s : M) (hs : s ∈ S) : Reach h u (r g.val x) (r (g*s).val x) := by
    have path : Reach h b x (r s.val x) :=
      ⟨p ⟨s,hs⟩,fun t => hb ⟨_,mem_iUnion.mpr ⟨⟨s,hs⟩,mem_range_self t⟩,rfl⟩⟩
    rw [Submonoid.coe_mul,hr.2.1]
    exact (path.translate hr eh g.val).mono ((min_le_left _ _).trans (le_add_of_nonneg_left g.property))
  refine ⟨u,fun g hg => conn (fun a : M => Reach h u x (r a.val x)) ?_ ?_ ⟨g,hg⟩⟩
  · simp only [Submonoid.coe_one,hr.1]
    exact ⟨Path.refl x, fun _ => min_le_right _ _⟩
  · intro a s hs
    exact ⟨fun h => h.trans (step _ _ hs),fun h => h.trans (step _ _ hs).symm⟩

variable [T2Space Y]

/-- A vertex can be joined to the basepoint orbit within a uniform height
loss. Finitely many orbit representatives suffice. -/
theorem vertex_paths (hr : FiniteCellAction K cw r)
    (fy : Fills 1 (univ : Set Y) univ) (ch : Continuous h)
    (eh : ∀ g y, h (r g y) = χ g + h y) (x : Y) :
    ∃ B L : ℝ, ∀ y ∈ skeletonLT (univ : Set Y) ((1 : ℕ) : ℕ∞),
      ∃ g, h y ≤ χ g + B ∧ Reach h (χ g + L) y (r g x) := by
  obtain ⟨A,fa,a,c,hc⟩ := orbitReps (hr.2.2.2.2.2.2 0)
  let v (i : A) := cw.map 0 (a i) 0
  obtain ⟨B,hB⟩ := (Set.finite_range (h ∘ v)).bddAbove
  choose p _ using fun i => path_of_fills (Nat.zero_lt_succ 0) fy (mem_univ (v i)) (mem_univ x)
  have hC : IsCompact (⋃ i : A, range (p i)) := isCompact_iUnion fun i => isCompact_range (p i).continuous
  obtain ⟨L,hL⟩ := (hC.image ch).bddBelow
  refine ⟨B,L,fun y hy => ?_⟩
  obtain ⟨k,hk,j,w,hw,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp hy
  have ek : k = 0 := Nat.lt_one_iff.mp (ENat.natCast_lt_natCast.mp hk)
  subst k
  obtain ⟨g,hg⟩ := hc j
  have ey : cw.map 0 j w = r g (v (c j)) := by
    rw [Subsingleton.elim w 0]
    exact (hg 0 (mem_closedBall_self zero_le_one)).symm
  change ∃ g, h (cw.map 0 j w) ≤ χ g + B ∧ Reach h (χ g + L) (cw.map 0 j w) (r g x)
  rw [ey]
  have path : Reach h L (v (c j)) x :=
    ⟨p (c j),fun t => hL ⟨_,mem_iUnion.mpr ⟨c j,mem_range_self t⟩,rfl⟩⟩
  exact ⟨g,(eh g _).trans_le (add_le_add_right (hB (mem_range_self (c j))) (χ g)),
    path.translate hr eh g⟩

/-- A controlled path in the nonnegative orbit can be moved to any desired
threshold by translating its basepoint. First lower to vertices. -/
theorem path_control (hc : RealCharacter K χ) (hr : FiniteCellAction K cw r)
    (hd : ∀ i > 1, IsEmpty (cw.cell i))
    (fy : Fills 1 (univ : Set Y) univ) (ch : Continuous h)
    (eh : ∀ g y, h (r g y) = χ g + h y) (x : Y)
    (R : Type) [CommRing R] [Nontrivial R] (fp : TypeFP (nonnegative χ hc) R 1) :
    ∀ t : ℝ, ∃ u ≤ t, Fills 1 {y | t ≤ h y} {y | u ≤ h y} := by
  obtain ⟨b,hb⟩ := positive_paths hc hr fy ch eh x R fp
  obtain ⟨B,L,vert⟩ := vertex_paths hr fy ch eh x
  intro t
  obtain ⟨v,hv,low⟩ := sphere_lower hd hr ch eh t
  obtain ⟨z,hz⟩ := char_large hc (B-v)
  let u := min v (min (v-B+L) (-χ z+b))
  have step (y) (hy : t ≤ h y) : Reach h u y (r z⁻¹ x) := by
    obtain ⟨F,cF,f0,f1,fv⟩ := low 0 (Nat.zero_lt_succ _) (fun _ => y) continuous_const (fun _ => hy)
    let a := ep 1 (by norm_num)
    have path : Reach h v y (F (1,a)) :=
      ⟨⟨⟨fun t => F (t,a),cF.comp (continuous_id.prodMk continuous_const)⟩,f0 a,rfl⟩,fun t => fv _⟩
    obtain ⟨g,hg,p⟩ := vert _ (f1 a)
    have low' : v ≤ h (F (1,a)) := fv _
    have pos : 0 ≤ χ (z*g) := by rw [hc.1];linarith
    have q := (hb _ pos).translate hr eh z⁻¹
    rw [← hr.2.1,inv_mul_cancel_left,char_inv hc] at q
    have h1 : u ≤ v := min_le_left _ _
    have h2 : u ≤ v-B+L := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : u ≤ -χ z+b := (min_le_right _ _).trans (min_le_right _ _)
    exact ((path.mono h1).trans (p.mono (by linarith))).trans (q.symm.mono h3)
  exact ⟨u,(min_le_left _ _).trans hv,fills_of_paths
    (fun y hy w hw => (step y hy).trans (step w hw).symm)⟩

end GeometricOne

/-- The two Sigma invariants agree in degree one whenever the group has type
F₁. This uses both the finite Cayley criterion and the actual controlled CW
definition, with arbitrary nontrivial commutative coefficient ring. -/
theorem sigma_one_comparison (ht : TypeF K 1) (χ : K → ℝ)
    (R : Type) [CommRing R] [Nontrivial R] :
    InSigma K χ 1 ↔ HomSigma K R χ 1 := by
  refine ⟨fun h => h.hom_one (Nat.zero_lt_succ 0) R,?_⟩
  rintro ⟨hc,fp⟩
  obtain ⟨Y,tY,t2,cw,r,⟨x⟩,hd,fy,hr⟩ := ht.finiteSigmaModel
  obtain ⟨h,ch,eh⟩ := equivariant_height hr hd hc
  exact ⟨hc,Or.inr ⟨Y,tY,t2,cw,r,h,⟨x⟩,hd,fy,hr,ch,eh,path_control hc hr hd fy ch eh x R fp⟩⟩

/-- Both comparison assertions in the project through degree one. -/
theorem comparison_low (hm : m ≤ 1) (R : Type) [CommRing R] :
    (TypeF K m → TypeFP K R m) ∧ (AllF K → ∀ χ, InSigma K χ m → HomSigma K R χ m) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h|h
  · subst m
    exact ⟨fun _ => fp_zero K R,fun _ _ hs => ⟨hs.1,fp_zero _ R⟩⟩
  · subst m
    exact ⟨fun hf => hf.fp_one (Nat.zero_lt_succ _) R,
      fun _ _ hs => hs.hom_one (Nat.zero_lt_succ _) R⟩

/-- Degree one of the central graph-action criterion, without a restriction on
the graph or the periods of the centre. Only the empty and single-vertex
stabilizers are needed. -/
theorem central_action_low {V : Type} (L : GraphAction K V) (hm : m ≤ 1)
    (ht : AllF (ProductGroup L)) (hc : RealCharacter K χ)
    (ho : OrbitTest L ⊤ m)
    (witness : ∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t) :
    InSigma (ProductGroup L) (fun g => χ g.right) m := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h|h
  · obtain ⟨x,hx⟩ := hc.2
    exact ⟨⟨fun g h => hc.1 g.right h.right,⟨1,x⟩,hx⟩,Or.inl h⟩
  subst m
  have : Group.FG (ProductGroup L) := (ht 1).fg (Nat.zero_lt_succ _)
  have : Group.FG K := Group.fg_of_surjective
    (f := (SemidirectProduct.rightHom : ProductGroup L →* K)) (fun g => ⟨⟨1,g⟩,rfl⟩)
  apply (sigma_one_comparison (ht 1) _ ℤ).mpr
  apply sigma_one_graph L χ hc ho
  · intro v
    let a : Cliques L 1 := ⟨fun _ => v,fun i j h => (h (Subsingleton.elim i j)).elim⟩
    obtain ⟨g,hg,_⟩ := witness 1 le_rfl a
    exact ⟨g.val,g.property.2 0,hg⟩
  · obtain ⟨z,hz,he⟩ := empty_clique_center L witness
    rcases ne_iff_lt_or_gt.mp hz with neg|pos
    · exact ⟨z⁻¹,by rw [char_inv hc];linarith,fun g => (he g).inv_left⟩
    exact ⟨z,pos,he⟩

end
end Schesler
