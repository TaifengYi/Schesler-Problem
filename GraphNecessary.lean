module
import all SolutionCore
import all Solution
public import Solution

open Finset Function Filter
namespace Schesler.Resolution
noncomputable section
open Bar

section Locality

variable {I G K M R : Type} [Monoid G] [Group K] [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} {ρ : G → M →ₗ[R] M}
    {w : Filter I} {f : Frame K G}

/-- Passing to a syzygy preserves uniform eventual vanishing on translates
of any fixed input. This holds for arbitrary filters of test cochains. -/
private theorem vanishing_next (p : Cover ρ) (z : I → Cochain G R M)
    (he : ∀ (l : List G) x, ∀ᶠ i in w, ∀ g, z i (l.map (g * ·)) (ρ g x) = 0) :
    ∀ (l : List G) x, ∀ᶠ i in w, ∀ g, nextClass p (z i) (l.map (g * ·)) (kerAct p g x) = 0 := by
  intro l x
  change ∀ᶠ i in w, ∀ g, cone p (z i) (l.map (g * ·)) (act g x.val) = 0
  generalize x.val = u
  induction u using Finsupp.induction with
  | zero => exact Eventually.of_forall (by simp)
  | single_add j a u _ _ ih =>
    filter_upwards [he (j.1 :: l) (p.proj (Finsupp.single j 1)), ih] with i hi hu g
    have e := hi g
    rw [List.map_cons, ← p.equiv, act_single] at e
    rw [map_add, map_add, hu g, add_zero, act_single, cone,
      Finsupp.linearCombination_single, e, smul_zero]

/-- A partial finite resolution forces any family of invariant cocycles
with escaping support to become exact. Invariance is only needed under K,
whereas the vanishing condition concerns translates by all of G. -/
private theorem eventually_exact [Module.Projective R M] (hf : finiteRes G R n M ρ)
    (z : I → Cochain G R M)
    (hz : ∀ i, Invariant f ρ (z i) (n+1) ∧ ∀ l, l.length = n+2 → δ (z i) l = 0)
    (he : ∀ (l : List G) x, ∀ᶠ i in w, ∀ g, z i (l.map (g * ·)) (ρ g x) = 0) :
    ∀ᶠ i in w, ∃ b : Cochain G R M, Invariant f ρ b n ∧ (n = 0 → b = 0) ∧
      ∀ l : List G, l.length = n+1 → z i l = δ b l := by
  induction n generalizing M with
  | zero =>
    obtain ⟨p⟩ := hf
    have same (i : I) (g : G) : z i [g] = z i [1] := by
      have e := (hz i).2 [1,g] rfl
      simpa only [δ, sub_zero, sub_eq_zero] using e
    have ev : ∀ᶠ i in w, ∀ j : Fin p.rank, ∀ g : G,
        z i [1] (p.proj (Finsupp.single (g,j) 1)) = 0 := by
      rw [eventually_all]
      intro j
      filter_upwards [he [1] (p.proj (Finsupp.single (1,j) 1))] with i hi g
      have e := hi g
      rw [← p.equiv, act_single, List.map_cons, List.map_nil, mul_one, same] at e
      exact e
    filter_upwards [ev] with i hi
    have zero : (z i [1]).comp p.proj = 0 := by
      apply free_ext
      rintro ⟨g,j⟩
      exact hi j g
    refine ⟨0,by intro g l hl x; rfl,fun _ => rfl,?_⟩
    rintro (_ | ⟨g, _ | ⟨j, l⟩⟩) hl
    · contradiction
    · rw [same]
      apply LinearMap.ext
      intro x
      obtain ⟨u,rfl⟩ := p.onto x
      simpa only [δ, Pi.zero_apply, zero_sub, neg_zero, LinearMap.zero_apply,
        LinearMap.comp_apply] using DFunLike.congr_fun zero u
    · simp at hl
  | succ n ih =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p.proj LinearMap.id p.onto
    have hs' (x : M) : p.proj (s x) = x := DFunLike.congr_fun hs x
    let q : Free G R p.rank →ₗ[R] p.proj.ker :=
      (LinearMap.id - s.comp p.proj).codRestrict p.proj.ker (fun u => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          map_sub, hs', sub_self])
    have hq : q.comp p.proj.ker.subtype = LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change x.val - s (p.proj x.val) = x.val
      rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero]
    let := Module.Projective.of_split p.proj.ker.subtype q hq
    filter_upwards [ih hp (fun i => nextClass p (z i)) (fun i => next_closed p (hz i))
      (vanishing_next p z he)] with i hi
    obtain ⟨b,hb,hb0,hδ⟩ := hi
    let v : Cochain G R (Free G R p.rank) :=
      fun l => cone p (z i) l - δ (prolong p q f b) l
    have hv : Invariant f act v (n+1) := by
      intro g l hl u
      simp only [v, LinearMap.sub_apply, cone_inv p (hz i).1 g l hl u,
        δ_inv (prolong_inv p q hb) g l hl u]
    have hk (l : List G) (hl : l.length = n+1) (x : p.proj.ker) : v l x.val = 0 := by
      simp only [v, LinearMap.sub_apply, δ_prolong p q hq hb0 l hl x, sub_eq_zero]
      exact DFunLike.congr_fun (hδ l hl) x
    refine ⟨_,descend_inv p s hs' v hv hk,by simp,?_⟩
    intro l hl
    apply LinearMap.ext
    intro x
    rw [δ_eval]
    change _ = del (fun u => v u (s x)) l
    rw [← δ_eval]
    unfold v
    rw [δ_sub, δ_sq, sub_zero, cone_boundary p l (fun g => (hz i).2 _ (by simp [hl])),
      LinearMap.comp_apply, hs']

private theorem eventually_box (f : Frame K G) (hf : TypeFP G R n) (hn : n ≠ 0)
    (z : I → List G → R)
    (hi : ∀ i g l, z i (l.map (f.inc g * ·)) = z i l)
    (hc : ∀ i (l : List G), l.length = n+2 → del (z i) l = 0)
    (he : ∀ l : List G, ∀ᶠ i in w, ∀ g : G, z i (l.map (g * ·)) = 0)
    (t : I → List K) (ht : ∀ i, (t i).length = n)
    (hcom : ∀ i, (t i).Pairwise Commute) :
    ∀ᶠ i in w, box (fun l => z i (l.map f.inc)) (t i) = 0 := by
  let φ : I → Cochain G R R := fun i l => LinearMap.toSpanSingleton R R (z i l)
  have hz (i : I) : Invariant f (fun _ => LinearMap.id) (φ i) (n+1) ∧
      ∀ l, l.length = n+2 → δ (φ i) l = 0 := by
    constructor
    · intro g l _ x
      simp only [φ,hi,LinearMap.id_apply]
    · intro l hl
      apply LinearMap.ext
      intro x
      rw [δ_eval]
      change del (fun u => x * z i u) l = 0
      rw [del_mul, hc i l hl, mul_zero]
  have ev : ∀ (l : List G) x, ∀ᶠ i in w, ∀ g, φ i (l.map (g * ·)) x = 0 := by
    intro l x
    filter_upwards [he l] with i hh g
    simp only [φ, LinearMap.toSpanSingleton_apply, hh, smul_zero]
  filter_upwards [eventually_exact hf φ hz ev] with i h
  obtain ⟨b,hb,_,hδ⟩ := h
  let u := fun l : List K => b (l.map f.inc) 1
  have hu : Fixed u n := by
    intro g l hl
    have hh := hb g (l.map f.inc) (by simp [hl]) 1
    simpa only [u, List.map_map, Function.comp_def, map_mul, LinearMap.id_apply] using hh
  refine Eq.trans (box_congr (t i) _ (del u) ?_)
    (box_boundary _ (hcom i) u (fun g _ l hl => hu g l (hl.trans (ht i)))
      (fun h => hn (by rw [← ht i, h];rfl)))
  intro l hl
  have ee := DFunLike.congr_fun (hδ (l.map f.inc) (by simp [hl,ht])) 1
  rw [δ_eval, del_map _ u f.inc l (fun _ _ => rfl)] at ee
  simpa only [φ,LinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using ee

end Locality
variable {H V R M : Type} [Group H] [CommRing R] [Monoid M] {n m : ℕ}

omit [Monoid M] in
private theorem cup_vanish {I : Type} {w : Filter I}
    (c : M → V →₀ ℤ) (F : I → M → List V → R)
    (hf : ∀ l, ∀ᶠ i in w, ∀ g, F i g l = 0) (x : M) (xs : List M) :
    ∀ᶠ i in w, ∀ g, cup c (F i g) x xs = 0 := by
  induction xs generalizing x F with
  | nil => exact hf []
  | cons y ys ih =>
    simp only [cup]
    generalize c y - c x = a
    induction a using Finsupp.induction with
    | zero => exact Eventually.of_forall (fun _ _ => map_zero _)
    | single_add v k a _ _ ha =>
      filter_upwards [ih (fun i g l => F i g (v :: l)) (fun l => hf (v :: l)) y, ha]
        with i hi hi' g
      simp only [map_add, lin_single, hi g, hi' g, smul_zero, add_zero]

/-- The alternating sum of the indicator of a single ordered clique
evaluated at that same clique is one. We need no ordering preserved by H. -/
private theorem alternating_one (L : GraphAction H V) (a : Cliques L n)
    (F : List V → R) (hf : ∀ l, F l ≠ 0 → l = List.ofFn a.val)
    (he : F (List.ofFn a.val) = 1) :
    alternating F (List.ofFn a.val) = 1 := by
  have hinj : Injective a.val := by
    intro i j h
    by_contra h'
    exact L.irr _ (h ▸ a.property i j h' : L.edge (a.val j) (a.val j))
  let r (x y : V) := ∃ i j, i < j ∧ a.val i = x ∧ a.val j = y
  have ha : ∀ x y, r x y → ¬r y x := by
    rintro _ _ ⟨i,j,h,rfl,rfl⟩ ⟨k,l,h',hk,hl⟩
    rw [hinj hk,hinj hl] at h'
    exact h.not_gt h'
  have hs : (List.ofFn a.val).Pairwise r :=
    List.pairwise_ofFn.mpr (fun i j h => ⟨i,j,h,rfl,rfl⟩)
  rw [alternating_sorted ha F (fun l h => by rw [hf l h]; exact hs) _ hs, he]

/-- A finite partial resolution forces finite generation of each ordered
clique set under the acting monoid. The Artin generators need only lift
to the monoid. No assumption on stabilizers or on a vertex order enters. -/
public theorem clique_generators_of_typeFP [Nontrivial R] (L : GraphAction H V)
    (φ : M →* ProductGroup L) (ι : RAAG L →* M)
    (hι : ∀ x, φ (ι x) = SemidirectProduct.inl x)
    (hf : TypeFP M R n) :
    ∃ s : Finset (Cliques L n), ∀ a : Cliques L n, ∃ b ∈ s, ∃ g : M,
      ∀ j, L.act (φ g).right (b.val j) = a.val j := by
  classical
  by_cases hn : n = 0
  · subst n
    let b : Cliques L 0 := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
    exact ⟨{b},fun _ => ⟨b,mem_singleton_self _,1,fun j => Fin.elim0 j⟩⟩
  by_contra! h
  choose a ha using h
  let w := (atTop : Filter (Finset (Cliques L n)))
  let f : Frame (RAAG L) M := {
    inc := ι
    back := fun g => (φ g).left
    equiv := by
      intro x g
      rw [map_mul,hι,SemidirectProduct.mul_left]
      change x * artinAction L 1 (φ g).left = _
      rw [map_one]
      rfl }
  let c (g : M) := (expon L (φ g).left).toAdd
  let e (g : M) := reindex L (φ g).right
  have hc (g x : M) : c (g*x) = c g + Finsupp.domCongr (e g) (c x) := by
    unfold c
    rw [map_mul, SemidirectProduct.mul_left, map_mul, toAdd_mul, expon_act]
    rfl
  have hi (x : RAAG L) (g : M) : c (f.inc x * g) = c (f.inc x) + c g := by
    have eq : e (f.inc x) = Equiv.refl _ := by
      change reindex L (φ (ι x)).right = _
      rw [hι]
      exact Equiv.ext L.one
    rw [hc,eq,Finsupp.domCongr_refl]
    rfl
  let l (s : Finset (Cliques L n)) := List.ofFn (a s).val
  let F (s : Finset (Cliques L n)) (xs : List V) : R := if xs = l s then 1 else 0
  have hF (xs : List V) : ∀ᶠ s in w, ∀ g, F s (xs.map (e g)) = 0 := by
    by_cases hx : ∃ b : Cliques L n, List.ofFn b.val = xs
    · obtain ⟨b,rfl⟩ := hx
      filter_upwards [eventually_ge_atTop ({b} : Finset (Cliques L n))] with s hs g
      apply ite_eq_right
      intro eq
      unfold l at eq
      rw [List.map_ofFn,List.ofFn_inj] at eq
      obtain ⟨j,hj⟩ := ha s b (hs (mem_singleton_self _)) g
      exact hj (congrFun eq j)
    · refine Eventually.of_forall fun s g => ite_eq_right fun eq => hx ?_
      let u := (φ g).right⁻¹
      refine ⟨⟨fun j => L.act u ((a s).val j),
        fun i j hij => L.preserve _ _ _ ((a s).property i j hij)⟩,?_⟩
      change List.ofFn (L.act u ∘ (a s).val) = xs
      rw [← List.map_ofFn, show List.ofFn (a s).val = xs.map (e g) from eq.symm,
        List.map_map, show L.act u ∘ e g = id from funext ((e g).symm_apply_apply), List.map_id]
  have esc (xs : List M) : ∀ᶠ s in w, ∀ g, cochain c (F s) (xs.map (g * ·)) = 0 := by
    cases xs with
    | nil => exact Eventually.of_forall (fun _ _ => rfl)
    | cons x xs =>
      filter_upwards [cup_vanish c (fun s g ys => F s (ys.map (e g))) hF x xs] with s hs g
      change cup c (F s) (g*x) (xs.map (g * ·)) = 0
      rw [cup_transport c _ _ (hc g)]
      exact hs g
  have inv (s : Finset (Cliques L n)) (x : RAAG L) (xs : List M) :
      cochain c (F s) (xs.map (f.inc x * ·)) = cochain c (F s) xs := by
    cases xs with
    | nil => rfl
    | cons y ys =>
      change cup c (F s) (f.inc x*y) (ys.map (f.inc x * ·)) = cup c (F s) y ys
      have eq : e (f.inc x) = Equiv.refl _ := by
        change reindex L (φ (ι x)).right = _
        rw [hι]
        exact Equiv.ext L.one
      rw [cup_transport c _ _ (hc (f.inc x)), eq]
      simp only [Equiv.coe_refl, List.map_id]
  have comm (s : Finset (Cliques L n)) : ((l s).map (letter L)).Pairwise Commute := by
    rw [List.pairwise_map]
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp
      (commute_letter L ((a s).property i j hij.ne)))
  obtain ⟨s,hs⟩ := (eventually_box f hf hn (fun s => cochain c (F s))
    inv (fun s => cocycle c (F s)) esc (fun s => (l s).map (letter L))
    (by simp [l]) comm).exists
  have pull : (fun xs => cochain c (F s) (xs.map f.inc)) = cochain (c ∘ f.inc) (F s) :=
    funext (cochain_map c (F s) f.inc)
  have step (v : V) (x : RAAG L) :
      (c ∘ f.inc) (letter L v * x) = Finsupp.single v 1 + (c ∘ f.inc) x := by
    rw [comp_apply,map_mul,hi]
    suffices c (f.inc (letter L v)) = Finsupp.single v 1 by rw [this,comp_apply]
    change (expon L (φ (ι (letter L v))).left).toAdd = _
    rw [hι]
    exact congrArg Multiplicative.toAdd (expon_letter L v)
  rw [pull, box_cup _ _ step, alternating_one L (a s) _ (fun _ hne =>
    by_contra fun hne' => hne (ite_eq_right hne')) (ite_eq_left rfl)] at hs
  exact one_ne_zero hs


private theorem clique_few (L : GraphAction H V) (K : Subgroup H)
    (s : Finset (Cliques L n)) (h : ∀ a : Cliques L n, ∃ b ∈ s, Related L K b a) :
    Few (Related (n:=n) L K) := by
  have code (a : Cliques L n) : ∃ b : ↥s, Related L K b.val a := by
    obtain ⟨b,hb,hba⟩ := h a
    exact ⟨⟨b,hb⟩,hba⟩
  choose c hc using code
  apply few_of_code c
  intro x y he
  have hx := hc x
  rw [he] at hx
  obtain ⟨g,hg,hgx⟩ := hx
  obtain ⟨u,hu,huy⟩ := hc y
  refine ⟨u*g⁻¹,K.mul_mem hu (K.inv_mem hg),fun i => ?_⟩
  rw [← hgx i,← L.mul,mul_assoc,inv_mul_cancel,mul_one,huy]

/-- Necessity for the entire graph-wreath group, without stabilizer hypotheses. -/
public theorem orbitTest_of_typeFP [Nontrivial R] (L : GraphAction H V)
    (hf : TypeFP (ProductGroup L) R m) : OrbitTest L ⊤ m := by
  intro n hn
  obtain ⟨s,hs⟩ := clique_generators_of_typeFP L (MonoidHom.id _) SemidirectProduct.inl
    (fun _ => rfl) (typeFP_of_le hn hf)
  apply clique_few L ⊤ s
  intro a
  obtain ⟨b,hb,g,hg⟩ := hs a
  exact ⟨b,hb,g.right,trivial,hg⟩

/-- Necessity also holds over any subgroup of actors. -/
public theorem orbitTest_preimage_of_typeFP [Nontrivial R] (L : GraphAction H V)
    (K : Subgroup H) (hf : TypeFP (preimageGroup L K) R m) : OrbitTest L K m :=
  (restrictOrbits L K m).mp (orbitTest_of_typeFP _ ((Circle.typeFP_equiv
    (restrictEquiv L K)).mpr hf))

end
end Schesler.Resolution

namespace Schesler
open Resolution

/-- The remaining constructive half of the geometric graph-wreath criterion. -/
@[expose] public def GraphWreathSufficiency : Prop :=
  ∀ (H V : Type) [Group H] (L : GraphAction H V),
    (∀ n, ∀ a : Fin n → V, AllF (pointFix L ⊤ a)) →
    ∀ m, OrbitTest L ⊤ m → TypeF (ProductGroup L) m

public theorem graphWreath_of_sufficiency (cp : Circle.ComparisonInput)
    (hp : GraphWreathSufficiency) : GraphWreathInput := by
  intro H V gr L h m
  exact ⟨fun hf => orbitTest_of_typeFP L ((cp _ m ℤ).1 hf),hp H V L h m⟩

end Schesler

namespace Schesler.Resolution
noncomputable section
variable {H V R : Type} [Group H] [CommRing R] [Nontrivial R] {m : ℕ}

/-- For any real character pulled back from the actors, homological Sigma
membership forces finitely many clique orbits and nonvanishing on each
pointwise clique stabilizer. The argument does not require discreteness
of the character or an invariant order on the graph. -/
public theorem graph_homSigma_necessary (L : GraphAction H V) (χ : H → ℝ)
    (hf : HomSigma (ProductGroup L) R (fun g => χ g.right) m) :
    OrbitTest L ⊤ m ∧ ∀ n ≤ m, ∀ a : Cliques L n,
      ∃ g : pointFix L ⊤ a.val, χ g.val ≠ 0 := by
  classical
  obtain ⟨hc,hf⟩ := hf
  have mul (g h : H) : χ (g*h) = χ g + χ h := hc.1 ⟨1,g⟩ ⟨1,h⟩
  have one : χ 1 = 0 := by
    have h := mul 1 1
    rw [one_mul] at h
    linarith
  have inv (g : H) : χ g⁻¹ = -χ g := by
    have h := mul g⁻¹ g
    rw [inv_mul_cancel,one] at h
    linarith
  have neg : ∃ g : H, χ g < 0 := by
    obtain ⟨a,ha⟩ := hc.2
    rcases lt_or_gt_of_ne ha with h|h
    · exact ⟨a.right,h⟩
    · exact ⟨a.right⁻¹, by rw [inv]; exact neg_lt_zero.mpr h⟩
  let M := nonnegative _ hc
  let ι : RAAG L →* M := {
    toFun := fun x => ⟨SemidirectProduct.inl x,show 0 ≤ χ 1 from one.ge⟩
    map_one' := Subtype.ext (map_one SemidirectProduct.inl)
    map_mul' := fun x y => Subtype.ext (map_mul SemidirectProduct.inl x y) }
  have gen (n : ℕ) (hn : n ≤ m) := clique_generators_of_typeFP L M.subtype ι
    (fun _ => rfl) (typeFP_of_le hn hf)
  constructor
  · intro n hn
    obtain ⟨s,hs⟩ := gen n hn
    apply clique_few L ⊤ s
    intro a
    obtain ⟨b,hb,g,hg⟩ := hs a
    exact ⟨b,hb,g.val.right,trivial,hg⟩
  intro n hn a
  obtain ⟨s,hs⟩ := gen n hn
  obtain ⟨b,hb,_⟩ := hs a
  have transport (u : Cliques L n) : ∃ k : H, Related L ⊤ u a →
      ∀ j, L.act k (u.val j) = a.val j := by
    by_cases h : Related L ⊤ u a
    · obtain ⟨k,_,hk⟩ := h
      exact ⟨k,fun _ => hk⟩
    · exact ⟨1,fun hh => (h hh).elim⟩
  choose k hk using transport
  obtain ⟨c,_,hmax⟩ := s.exists_max_image (fun u => χ (k u)) ⟨b,hb⟩
  obtain ⟨z,hz⟩ := neg
  let t := z * (k c)⁻¹
  let u : Cliques L n := ⟨fun j => L.act t (a.val j),fun i j h =>
    L.preserve _ _ _ (a.property i j h)⟩
  obtain ⟨v,hv,g,hg⟩ := hs u
  let r := t⁻¹ * g.val.right
  have hr (j : Fin n) : L.act r (v.val j) = a.val j := by
    have hg_j := hg j
    change L.act g.val.right (v.val j) = L.act t (a.val j) at hg_j
    unfold r
    rw [L.mul,hg_j,← L.mul,inv_mul_cancel,L.one]
  have hkv := hk v ⟨r,trivial,hr⟩
  refine ⟨⟨r * (k v)⁻¹,trivial,fun j => ?_⟩,?_⟩
  · rw [← hkv j,← L.mul, mul_assoc, inv_mul_cancel,mul_one,hr,hkv]
  · change χ (r * (k v)⁻¹) ≠ 0
    have hp : 0 ≤ χ g.val.right := g.property
    unfold r t
    rw [mul,mul,inv,inv,mul,inv]
    linarith [hmax v hv]

end
end Schesler.Resolution
