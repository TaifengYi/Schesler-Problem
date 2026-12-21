module
public import Solution
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section

open Topology Function
namespace Schesler
noncomputable section

variable {Y E G : Type} [Group G] [TopologicalSpace Y] [TopologicalSpace E] {p : E → Y}

/-- Lift a map from a contractible space with a prescribed value. A contraction
need not fix the prescribed point, so first lift its track from the desired
value, then lift the reversed contraction from the resulting constant map. -/
theorem cover_lift_contractible {A : Type} [TopologicalSpace A] [ContractibleSpace A]
    (hc : IsCoveringMap p) {F : A → Y} (hF : Continuous F) (x : A) (y : E)
    (hxy : F x = p y) : ∃ f : A → E, Continuous f ∧ p ∘ f = F ∧ f x = y := by
  obtain ⟨b,⟨H⟩⟩ := id_nullhomotopic A
  let γ : C(unitInterval, Y) := ⟨fun t => F (H (t,x)),
    hF.comp (H.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have h₀ : γ 0 = p y := by
    change F (H (0,x)) = _
    rw [H.apply_zero]
    exact hxy
  let Γ := hc.liftPath γ y h₀
  have proj (t : unitInterval) : p (Γ t) = F (H (t,x)) :=
    congrFun (hc.liftPath_lifts γ y h₀) t
  let W : C(unitInterval × A, Y) := ⟨fun z => F (H.symm z),hF.comp H.symm.continuous⟩
  let C := ContinuousMap.const A (Γ 1)
  have start (a : A) : W (0,a) = p (C a) := by
    change F (H.symm (0,a)) = p (Γ 1)
    rw [H.symm.apply_zero, proj, H.apply_one]
    rfl
  let L := hc.liftHomotopy W C start
  have hl (t : unitInterval) (a : A) : p (L (t,a)) = F (H.symm (t,a)) :=
    congrFun (hc.liftHomotopy_lifts W C start) (t,a)
  refine ⟨fun a => L (1,a), L.continuous.comp (continuous_const.prodMk continuous_id), ?_, ?_⟩
  · funext a
    change p (L (1,a)) = F a
    rw [hl,H.symm.apply_one]
    rfl
  · have eq : (fun t => L (t,x)) = Γ ∘ unitInterval.symm := by
      refine hc.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        (Γ.continuous.comp unitInterval.continuous_symm) ?_ 0 ?_
      · funext t
        change p (L (t,x)) = p (Γ (unitInterval.symm t))
        rw [hl, proj, H.symm_apply]
      · rw [comp_apply, unitInterval.symm_zero]
        exact hc.liftHomotopy_zero W C start x
    have h := congrFun eq 1
    rw [comp_apply, unitInterval.symm_one] at h
    exact h.trans (hc.liftPath_zero γ y h₀)

theorem cover_t2 [T2Space Y] (hc : IsCoveringMap p) : T2Space E := by
  constructor
  intro x y h
  by_cases he : p x = p y
  · exact hc.isSeparatedMap x y he h
  obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation he
  exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hc.continuous, hV.preimage hc.continuous,
    hx, hy, hd.preimage p⟩

/-- For a contractible total space the deck group is transitive on fibers.
The two lifts sending x to y and y to x are mutually inverse by uniqueness. -/
theorem deck_transitive [ContractibleSpace E] (hc : IsCoveringMap p)
    (x y : E) (h : p x = p y) : ∃ g : deck p, g • x = y := by
  obtain ⟨f,hf,hpf,hfx⟩ := cover_lift_contractible hc hc.continuous x y h
  obtain ⟨g,hg,hpg,hgy⟩ := cover_lift_contractible hc hc.continuous y x h.symm
  have left : g ∘ f = id := hc.eq_of_comp_eq (hg.comp hf) continuous_id
    (by rw [← comp_assoc,hpg,hpf,comp_id]) x (by rw [comp_apply,hfx,hgy,id_eq])
  have right : f ∘ g = id := hc.eq_of_comp_eq (hf.comp hg) continuous_id
    (by rw [← comp_assoc,hpf,hpg,comp_id]) y (by rw [comp_apply,hgy,hfx,id_eq])
  let d : E ≃ₜ E := {
    toFun := f
    invFun := g
    left_inv := fun z => congrFun left z
    right_inv := fun z => congrFun right z
    continuous_toFun := hf
    continuous_invFun := hg }
  exact ⟨⟨d,hpf⟩,hfx⟩

theorem deck_quotient [ContractibleSpace E] (hp : Surjective p) (hc : IsCoveringMap p) :
    IsQuotientCoveringMap p (deck p) where
  __ := hc.isQuotientMap hp
  apply_eq_iff_mem_orbit := by
    intro x y
    exact ⟨fun h => deck_transitive hc y x h.symm,
      fun ⟨g,h⟩ => h ▸ deck.proj_smul g y⟩
  disjoint := by
    intro x
    obtain ⟨U,hU,hx,hinj⟩ := hc.isLocalHomeomorph.isLocallyInjective x
    refine ⟨U,hU.mem_nhds hx,?_⟩
    rintro g ⟨_,⟨y,hy,rfl⟩,hgy⟩
    have h : g • y = y := hinj hgy hy (deck.proj_smul g y)
    have eq : (g.val : E → E) = id :=
      hc.eq_of_comp_eq g.val.continuous continuous_id (deck.comp_eq g) y h
    exact Subtype.ext (Homeomorph.ext fun z => congrFun eq z)

/-- Compact subsets meet only finitely many of their translates. The
compact relation of pairs in one fiber is covered by open rectangles on
each of which at most one transporter occurs. No local compactness is needed. -/
theorem quotient_compact_finite [T2Space Y] [MulAction G E] (hq : IsQuotientCoveringMap p G)
    (K : Set E) (hk : IsCompact K) : {g : G | ∃ x ∈ K, g • x ∈ K}.Finite := by
  let S : Set (E × E) := (K ×ˢ K) ∩ {z | p z.1 = p z.2}
  have hs : IsCompact S := (hk.prod hk).inter_right
    (isClosed_eq (hq.continuous.comp continuous_fst) (hq.continuous.comp continuous_snd))
  have slice (z : S) : ∃ g : G, ∃ U : Set (E × E), IsOpen U ∧ z.val ∈ U ∧
      ∀ x : E, ∀ t : G, (x, t • x) ∈ U → t = g := by
    obtain ⟨g,hg⟩ := hq.apply_eq_iff_mem_orbit.mp (show p z.val.2 = p z.val.1 from z.property.2.symm)
    obtain ⟨V,hV,hz,hv⟩ := hq.isLocalHomeomorph.isLocallyInjective z.val.2
    have cg := hq.continuous_const_smul g
    refine ⟨g,_,(hV.preimage cg).prod hV, ⟨?_,hz⟩,?_⟩
    · change g • z.val.1 = z.val.2 at hg
      exact Set.mem_preimage.mpr (hg.symm ▸ hz)
    · intro x t hx
      exact hq.isCancelSMul.right_cancel t g x (hv hx.2 hx.1
        ((hq.map_smul t).trans (hq.map_smul g).symm))
  choose g U hu hm ht using slice
  obtain ⟨s,hs'⟩ := hs.elim_finite_subcover U hu (fun z hz => Set.mem_iUnion.mpr
    ⟨⟨z,hz⟩,hm ⟨z,hz⟩⟩)
  apply (s.finite_toSet.image g).subset
  rintro t ⟨x,hx,htx⟩
  have hz : (x,t • x) ∈ S := ⟨⟨hx,htx⟩,(hq.map_smul t).symm⟩
  obtain ⟨z,hzs,hzu⟩ := Set.mem_iUnion₂.mp (hs' hz)
  exact ⟨z,hzs,(ht z x t hzu).symm⟩

/-- The group of a classifying space acts freely on the given contractible
total space, with the fibers as orbits and with finite compact transporters. -/
theorem cover_action [T2Space Y] [ContractibleSpace E] (y : Y)
    (e : FundamentalGroup Y y ≃* G) (p : E → Y) (hp : Surjective p) (hc : IsCoveringMap p) :
    T2Space E ∧ ∃ r : G → E → E, (∀ x, r 1 x = x) ∧
      (∀ g h x, r (g*h) x = r g (r h x)) ∧ (∀ g, Continuous (r g)) ∧
      (∀ g x, r g x = x → g = 1) ∧
      (∀ K : Set E, IsCompact K → {g | ∃ x ∈ K, r g x ∈ K}.Finite) ∧
      (∀ g x, p (r g x) = p x) ∧ (∀ x x', p x = p x' → ∃ g, r g x = x') := by
  have hq := deck_quotient hp hc
  let z : p ⁻¹' {y} := ⟨(hp y).choose,(hp y).choose_spec⟩
  let d : G ≃* deck p := (e.symm.trans (hq.fundamentalGroupEquiv z)).trans (MulEquiv.inv' _).symm
  refine ⟨cover_t2 hc,fun g x => d g • x,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [map_one,one_smul]
  · intro g h x
    simp only [map_mul,mul_smul]
  · exact fun g => continuous_const_smul (d g)
  · intro g x hx
    apply d.injective
    rw [map_one]
    exact isCancelSMul_iff_eq_one_of_smul_eq.mp hq.isCancelSMul _ _ hx
  · intro K hk
    exact (quotient_compact_finite hq K hk).preimage d.injective.injOn
  · exact fun g x => deck.proj_smul (d g) x
  · intro x x' hx
    obtain ⟨g,hg⟩ := deck_transitive hc x x' hx
    exact ⟨d.symm g, by simp only [d.apply_symm_apply,hg]⟩

end
end Schesler
