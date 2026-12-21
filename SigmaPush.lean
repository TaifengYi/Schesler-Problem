/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaAscent

@[expose] public section


open Function Topology Topology.CWComplex Metric

namespace Schesler
noncomputable section

variable {K Y : Type} [Group K] [TopologicalSpace Y]
    {cw : CWComplex (Set.univ : Set Y)} {r : K → Y → Y} {m : ℕ} {χ : K → ℝ}

/-- A continuous equivariant self-map increasing height by a uniform positive amount.
It need not preserve the skeleton. -/
def RaisesHeight (r : K → Y → Y) (h : Y → ℝ) : Prop :=
  ∃ (p : Y → Y) (δ : ℝ), Continuous p ∧ (∀ g y, p (r g y) = r g (p y)) ∧
    0 < δ ∧ ∀ y, h y + δ ≤ h (p y)

omit [TopologicalSpace Y] in
private theorem iterate_height {h : Y → ℝ} {p : Y → Y} {δ : ℝ}
    (hp : ∀ y, h y + δ ≤ h (p y)) (n : ℕ) (y : Y) :
    h y + n * δ ≤ h (p^[n] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (add_le_add_left ih δ).trans (hp _)

/-- Concatenate the successive translates of one controlled homotopy. The
lower bound is independent of the number of translates. -/
private theorem iterate_homotopy {X : Type} [TopologicalSpace X] {h : Y → ℝ}
    {p : Y → Y} {δ : ℝ} (cp : Continuous p) (hd : 0 < δ)
    (hp : ∀ y, h y + δ ≤ h (p y)) {u : ℝ}
    (F : unitInterval × X → Y) (cF : Continuous F) (eF : ∀ x, F (1,x) = p (F (0,x)))
    (hF : ∀ x, u ≤ h (F x)) (n : ℕ) :
    ∃ V : unitInterval × X → Y, Continuous V ∧ (∀ x, V (0,x) = F (0,x)) ∧
      (∀ x, V (1,x) = p^[n] (F (0,x))) ∧ ∀ x, u ≤ h (V x) := by
  induction n with
  | zero =>
    exact ⟨fun x => F (0,x.2),cF.comp (continuous_const.prodMk continuous_snd),
      fun _ => rfl, fun _ => rfl,fun x => hF (0,x.2)⟩
  | succ n ih =>
    obtain ⟨V,cV,v0,v1,hV⟩ := ih
    have he (x) : V (1,x) = (p^[n] ∘ F) (0,x) := v1 x
    have hg (x) : u ≤ h ((p^[n] ∘ F) x) :=
      ((hF x).trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg n) hd.le))).trans (iterate_height hp n (F x))
    obtain ⟨W,cW,w0,w1,hW⟩ := join_controlled V _ cV ((cp.iterate n).comp cF) he hV hg
    refine ⟨W,cW,fun x => (w0 x).trans (v0 x),fun x => ?_,hW⟩
    rw [w1,comp_apply,eF,iterate_succ_apply]

variable [T2Space Y]

/-- The height-raising criterion for controlled sphere fillings. The homotopy
is only required on the lower skeleton. Arbitrary fillings of a given sphere
can be raised as far as needed by compactness of the parameter space. -/
theorem controlled_of_raises {h : Y → ℝ} (hr : FiniteCellAction K cw r)
    (hd : ∀ i > m, IsEmpty (cw.cell i)) (ny : Nonempty Y)
    (fy : Fills m (Set.univ : Set Y) Set.univ)
    (ch : Continuous h) (eh : ∀ g y, h (r g y) = χ g + h y)
    (lower : LowerSpheres cw m h) (raise : RaisesHeight r h) :
    ∀ t : ℝ, ∃ u ≤ t, Fills m {y | t ≤ h y} {y | u ≤ h y} := by
  obtain ⟨p,δ,cp,ep,dpos,hp⟩ := raise
  obtain ⟨H,cH,eH,hH⟩ := cell_homotopy hr hr.1 hr.2.1 hr.2.2.1 ny fy
    continuous_id cp (fun _ _ => rfl) ep
  obtain ⟨C,hC⟩ := hr.homotopy_lag hd ch eh (skeletonLT (Set.univ : Set Y) (m : ℕ∞)).closed
    (fun g => cell_action_maps_skeleton hr g m) cH eH
  intro t
  obtain ⟨v,hv,low⟩ := lower t
  let u := min v (C+v)
  refine ⟨u,(min_le_left _ _).trans hv,fun n hn f cf hf => ?_⟩
  obtain ⟨F,cF,f0,f1,fv⟩ := low n hn f cf hf
  let X := Prism.Rim (n+1)
  let a : X → Y := fun x => F (1,x)
  have ca : Continuous a := cF.comp (continuous_const.prodMk continuous_id)
  have cHa : Continuous (H ∘ a) := cH.comp_continuous ca f1
  let G : unitInterval × X → Y := fun x => H (a x.2) x.1
  have cG : Continuous G := (cHa.comp continuous_snd).eval continuous_fst
  have g0 (x) : G (0,x) = a x := (hH _ (f1 x)).1
  have g1 (x) : G (1,x) = p (G (0,x)) := (hH _ (f1 x)).2.trans (congrArg p (g0 x).symm)
  have hG (x) : u ≤ h (G x) := (min_le_right _ _).trans
    ((add_le_add_right (fv (1,x.2)) C).trans (hC _ (f1 x.2) x.1))
  obtain ⟨z,T,cT,t0,t1,_⟩ := fy n hn a ca (fun _ => Set.mem_univ _)
  obtain ⟨b,hb⟩ := (isCompact_univ.image (ch.comp cT)).bddBelow
  obtain ⟨N,hN⟩ := exists_nat_gt ((u - b)/δ)
  have hu (x) : u ≤ h ((p^[N] ∘ T) x) := by
    have hb' : b ≤ h (T x) := hb ⟨x,Set.mem_univ _,rfl⟩
    exact le_trans (by linarith [(div_lt_iff₀ dpos).mp hN]) (iterate_height hp N (T x))
  obtain ⟨V,cV,v0,v1,hV⟩ := iterate_homotopy cp dpos hp G cG g1 hG N
  obtain ⟨W,cW,w0,w1,hW⟩ := join_controlled F V cF cV
    (fun x => ((v0 x).trans (g0 x)).symm) (fun x => (min_le_left _ _).trans (fv x)) hV
  obtain ⟨U,cU,u0,u1,hU⟩ := join_controlled W _ cW ((cp.iterate N).comp cT)
    (fun x => (w1 x).trans ((v1 x).trans (congrArg p^[N] ((g0 x).trans (t0 x).symm)))) hW hu
  exact ⟨p^[N] z,U,cU,fun x => (u0 x).trans ((w0 x).trans (f0 x)),
    fun x => (u1 x).trans (congrArg p^[N] (t1 x)),hU⟩

omit [T2Space Y] in
/-- A character detecting the centre admits a height-raising map on every model. -/
theorem raises_of_central {h : Y → ℝ} (hr : FiniteCellAction K cw r)
    (hc : RealCharacter K χ) (eh : ∀ g y, h (r g y) = χ g + h y)
    (hz : ∃ z, χ z ≠ 0 ∧ ∀ g, Commute z g) : RaisesHeight r h := by
  obtain ⟨z,hz,hcen⟩ := hz
  have hp : ∃ b, 0 < χ b ∧ ∀ g, Commute b g := by
    rcases ne_iff_lt_or_gt.mp hz with hn|hp
    · have h1 : χ 1 = 0 := by
        have e := hc.1 1 1
        rw [one_mul] at e
        linarith
      have e := hc.1 z z⁻¹
      rw [mul_inv_cancel,h1] at e
      exact ⟨z⁻¹,by linarith, fun g => (hcen g).inv_left⟩
    exact ⟨z,hp,hcen⟩
  obtain ⟨b,hb,hcom⟩ := hp
  exact ⟨r b, χ b, hr.2.2.1 b,
    fun g y => by rw [← hr.2.1,← hr.2.1,(hcom g).eq],hb,fun y => by rw [eh,add_comm]⟩


variable {V : Type}

/-- Nonvanishing on all stabilizer centres is stronger than nonvanishing on
the centre of the acting group. A witness on the empty clique gives the latter. -/
theorem empty_clique_center (L : GraphAction K V)
    (witness : ∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t) :
    ∃ z : K, χ z ≠ 0 ∧ ∀ g, Commute z g := by
  let a : Cliques L 0 := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  obtain ⟨z,hz,he⟩ := witness 0 (Nat.zero_le m) a
  exact ⟨z.val,hz,fun g => congrArg Subtype.val
    (he ⟨g,Subgroup.mem_top g,fun i => Fin.elim0 i⟩).eq⟩

/-- If each vertex has finite orbit under a central element and the group has
finitely many vertex orbits, one positive power fixes all vertices at once. -/
theorem common_period (L : GraphAction K V) (hm : 0 < m) (ho : OrbitTest L ⊤ m)
    (z : K) (hz : ∀ g, Commute z g)
    (period : ∀ v, ∃ k : ℕ, 0 < k ∧ L.act (z^k) v = v) :
    ∃ n : ℕ, 0 < n ∧ ∀ v, L.act (z^n) v = v := by
  classical
  let c (v : V) : Cliques L 1 := ⟨fun _ => v,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨k,f,hf⟩ := ho 1 hm
  let a := f ∘ c
  let I := Set.range a
  let e (i : I) := i.property.choose
  choose b hb pe using fun i : I => period (e i)
  let _ := Fintype.ofFinite I
  let n := ∏ i, b i
  refine ⟨n,Finset.prod_pos (fun i _ => hb i),fun v => ?_⟩
  let i : I := ⟨a v,v,rfl⟩
  obtain ⟨g,_,h⟩ := hf (c (e i)) (c v) (i.property.choose_spec)
  have eh : L.act g (e i) = v := h 0
  have hfix : L.act (z^n) (e i) = e i := by
    obtain ⟨d,hd⟩ : b i ∣ n := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    rw [hd,pow_mul]
    clear hd
    induction d with
    | zero => rw [pow_zero,L.one]
    | succ d ih => rw [pow_succ,L.mul,pe,ih]
  calc
    L.act (z^n) v = L.act (z^n * g) (e i) := by rw [L.mul,eh]
    _ = L.act (g * z^n) (e i) := by rw [((hz g).pow_left n).eq]
    _ = v := by rw [L.mul,hfix,eh]

/-- A central witness acting trivially on all vertices centralizes the Artin factor. -/
theorem artin_center (L : GraphAction K V) (z : K) (hz : ∀ g, Commute z g)
    (fix : ∀ v, L.act z v = v) :
    ∀ g : ProductGroup L, Commute (SemidirectProduct.inr z) g := by
  have triv : permute L z = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro v
    change permute L z (letter L v) = letter L v
    rw [perm_letter,fix]
  intro g
  apply SemidirectProduct.ext
  · change 1 * permute L z g.left = g.left * permute L g.right 1
    rw [triv,MonoidHom.id_apply,map_one,one_mul,mul_one]
  · exact (hz g.right).eq

theorem period_of_finite (L : GraphAction K V) (z : K)
    (h : ∀ v, (Set.range fun k : ℕ => L.act (z^k) v).Finite) :
    ∀ v, ∃ k : ℕ, 0 < k ∧ L.act (z^k) v = v := by
  intro v
  let f := fun k : ℕ => L.act (z^k) v
  let _ : Finite (Set.range f) := h v
  obtain ⟨a,b,hab,e⟩ := Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization f)
  have he : f a = f b := congrArg Subtype.val e
  have step (i j : ℕ) (hij : i < j) (hij' : f i = f j) :
      ∃ k : ℕ, 0 < k ∧ L.act (z^k) v = v := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine ⟨k+1,Nat.succ_pos _,?_⟩
    have e' := congrArg (L.act ((z^i)⁻¹)) hij'.symm
    unfold f at e'
    rwa [Nat.add_assoc,pow_add z i,← L.mul,← L.mul,inv_mul_cancel_left,inv_mul_cancel,L.one] at e'
  rcases ne_iff_lt_or_gt.mp hab with h'|h'
  · exact step _ _ h' he
  · exact step _ _ h' he.symm

/-- The empty-clique condition yields a detected central element of the product
whenever all central cyclic actions on vertices are locally periodic. -/
theorem periodic_graph_center (L : GraphAction K V)
    (hc : RealCharacter K χ) (hm : 0 < m) (ho : OrbitTest L ⊤ m)
    (witness : ∀ n ≤ m, ∀ a : Cliques L n, ∃ g : pointFix L ⊤ a.val,
        χ g.val ≠ 0 ∧ ∀ t, Commute g t)
    (period : ∀ z : K, (∀ g, Commute z g) →
      ∀ v, (Set.range fun k : ℕ => L.act (z^k) v).Finite) :
    ∃ b : ProductGroup L, χ b.right ≠ 0 ∧ ∀ g, Commute b g := by
  obtain ⟨z,hz,he⟩ := empty_clique_center L witness
  obtain ⟨n,hn,fix⟩ := common_period L hm ho z he (period_of_finite L z (period z he))
  refine ⟨SemidirectProduct.inr (z^n),?_,artin_center L _ (fun g => (he g).pow_left n) fix⟩
  have hp (k : ℕ) : χ (z ^ k) = (k : ℝ) * χ z := by
    induction k with
    | zero =>
      have h := hc.1 1 1
      rw [one_mul] at h
      rw [pow_zero,Nat.cast_zero,zero_mul]
      linarith
    | succ k ih => rw [pow_succ,hc.1,ih,Nat.cast_succ,add_mul,one_mul]
  change χ (z^n) ≠ 0
  rw [hp]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hz

end
end Schesler
