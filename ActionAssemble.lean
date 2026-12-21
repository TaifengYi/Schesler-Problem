/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import TypeFModel
public import ProductBase
public import CWProduct
public import ComparisonMaps

@[expose] public section


open Function Topology Topology.CWComplex Metric Set
namespace Schesler
noncomputable section
namespace WeakProd

variable {E Y G : Type} [Group G] [TopologicalSpace E] [TopologicalSpace Y]
    [T2Space E] [T2Space Y] {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)}
    {m n : ℕ}

theorem fills_of [ContractibleSpace E] (fy : Fills m (univ : Set Y) univ) :
    Fills m (univ : Set (WeakProd d c)) univ := by
  intro k hk f hf _
  obtain ⟨a,u,cu,u0,u1,_⟩ := contractible_fills m k hk (fst ∘ f)
    ((continuous_fst d c).comp hf) (fun _ => mem_univ _)
  obtain ⟨b,v,cv,v0,v1,_⟩ := fy k hk (snd ∘ f)
    ((continuous_snd d c).comp hf) (fun _ => mem_univ _)
  exact ⟨⟨a,b⟩,_,continuous_mk cu cv, fun z => congrArg₂ WeakProd.mk (u0 z) (v0 z),
    fun z => congrArg₂ WeakProd.mk (u1 z) (v1 z),fun _ => mem_univ _⟩

theorem act_level (L : ChartAction G d) (A : ChartAction G c) (g : G) :
    MapsTo (act L A g) (level d c n) (level d c n) := by
  rintro x ⟨k,j,h,hk,hj⟩
  exact ⟨k,j,h,L.maps_skeleton g k hk,A.maps_skeleton g j hj⟩

theorem mono_level (h : n ≤ m) : level d c n ⊆ level d c m := by
  rintro x ⟨k,j,e,hk,hj⟩
  exact ⟨k,j,e.trans h,hk,hj⟩

attribute [local instance] Stage.cw
theorem factor [ContractibleSpace E] (D : CWComplex (univ : Set (WeakProd d c)))
    (ident : ∀ l : ℕ, level d c l = (skeleton (univ : Set (WeakProd d c)) (l : ℕ∞) : Set _))
    (charts : ∀ (Z : Type) [TopologicalSpace Z] (l : ℕ) (p : WeakProd d c → Z),
      ChartContinuous l p → ContinuousOn p (level d c l))
    (ny : Nonempty Y) (fy : Fills m (univ : Set Y) univ)
    (L : ChartAction G d) (A : ChartAction G c)
    (free : ∀ g x, L.run g x = x → g = 1)
    (ho : ∀ j ≤ m, A.finiteOrbits j)
    (hs : ∀ j ≤ m, ∀ a : c.cell j, TypeF (A.fixCell a) (m-j))
    (hc : Compression) (hn : n < m) (X : Stage G m n) (hX : X.Good) : X.FiniteTest := by
  have hact := X.finite_action hn.le
  have hf : Fills (n+1) (univ : Set (WeakProd d c)) univ :=
    fills_of (fun k hk => fy k (hk.trans_le hn))
  have hnz : Nonempty (WeakProd d c) := ⟨⟨Classical.arbitrary E, Classical.choice ny⟩⟩
  let P (_ : X.E) (z : WeakProd d c) := z ∈ level d c n
  obtain ⟨a,ca,ea,ha⟩ := cell_section (m := n+1) hact (act_one L A)
    (act_mul L A) (act_continuous L A) hnz P
    (fun g _ _ h => act_level L A g h) (fun k hk _ f cf ef => by
      obtain ⟨u,cu,eu⟩ := fills_disk hnz hf hk.le f cf
      obtain ⟨v,cv,hv,ev⟩ := Lowering.relative_disk D (Nat.lt_succ_iff.mp hk) cu
      refine ⟨v,cv,fun x => ?_,fun x => ?_⟩
      · apply Eq.trans _ (eu x)
        apply ev
        rw [eu]
        exact (ident n ▸ (show f x ∈ level d c n from ef x) : f x ∈
          (skeleton (univ : Set (WeakProd d c)) (n : ℕ∞) : Set _))
      · unfold P
        rw [ident]
        exact hv x)
  have htop := skeletonLT_top_of_dim (cw := X.cw) X.dim
  rw [htop] at ca
  have ac := continuousOn_univ.mp ca
  have full (x) : x ∈ (skeletonLT (univ : Set X.E) ((n+1 : ℕ) : ℕ∞) : Set X.E) :=
    htop.symm ▸ mem_univ _
  have hmem (x) : a x ∈ level d c n := ha x (full x)
  obtain ⟨b,cb,eb,I,hI,f,cf,ext⟩ := hc L A n free
    (fun j e => ho j (e.trans hn)) (fun j e w => (hs j (e.trans hn) w).mono (Nat.sub_le_sub_right hn j))
    X.ne hX X.r X.one X.mul X.cont
  have eba (g : G) (x) : (b ∘ a) (X.r g x) = X.r g ((b ∘ a) x) :=
    (congrArg b (ea g x (full x))).trans (eb g _ (hmem x))
  obtain ⟨J,hJ,q,cq,pr⟩ := finite_prisms hact X.dim X.ne hX (b ∘ a)
    ((charts _ n b cb).comp_continuous ac hmem) eba
  refine ⟨I ⊕ J,inferInstance,Sum.elim f q,?_,?_⟩
  · rintro (i|j)
    · exact cf i
    · exact cq j
  intro W i fill
  obtain ⟨p,cp,ep⟩ := ext W.E W.r W.one W.mul W.cont i.incl i.emb.continuous
    i.equiv (fun u => fill (.inl u))
  obtain ⟨H,cH,hH⟩ := pr W.E W.r W.cont i.incl i.emb.continuous i.equiv (fun u => fill (.inr u))
  let T := level d c (n+1)
  let a' : X.E → T := fun x => ⟨a x,mono_level (Nat.le_succ n) (hmem x)⟩
  have ft : Fills (n+1) (univ : Set ↥T) univ := by
    unfold T
    rw [ident]
    exact skeleton_fills_of D (n+1) hnz hf
  exact fills_of_factor i.emb.isEmbedding (a := a') (ac.subtype_mk _)
    (c := fun z : T => p z.val) (charts _ _ _ cp).domRestrict ft H cH
    (fun x => ⟨(hH x).1, (hH x).2.trans (ep (hmem x)).symm⟩)


theorem level_eq (d : CWComplex (univ : Set E)) (c : CWComplex (univ : Set Y)) (l : ℕ) :
    level d c l = (skeleton (univ : Set (WeakProd d c)) (l : ℕ∞) : Set _) :=
  Set.ext fun x => (mem_skeleton d c l x).symm

theorem chart_cont {Z : Type} [TopologicalSpace Z] {p : WeakProd d c → Z} {l : ℕ}
    (h : ChartContinuous l p) : ContinuousOn p (level d c l) := by
  rw [level_eq,skeleton,← Nat.cast_succ]
  apply continuousOn_skeletonLT
  intro n hn a
  change PairCell d c n at a
  obtain ⟨k,j,rfl,u,v⟩ := a
  apply ((h k j (Nat.lt_succ_iff.mp hn) u v).comp (Prism.combine k j).symm.continuous).congr
  intro x
  change p (chart d c u v ((Prism.combine k j).symm x)) = _
  rw [← pair_chart,Homeomorph.apply_symm_apply]

end WeakProd

open WeakProd

/-- The finite-orbit action criterion only requires connectivity through
degree m−1. Its proof uses finite families of attaching maps in the weak
product with a free contractible G-complex. -/
theorem action_of_compression (hc : Compression)
    {G Y : Type} [Group G] [TopologicalSpace Y] [T2Space Y]
    (c : CWComplex (univ : Set Y)) (A : ChartAction G c) (m : ℕ)
    (ny : Nonempty Y) (fy : Fills m (univ : Set Y) univ)
    (ho : ∀ j ≤ m, A.finiteOrbits j)
    (hs : ∀ j ≤ m, ∀ a : c.cell j, TypeF (A.fixCell a) (m-j)) : TypeF G m := by
  obtain ⟨E,t,t2,hE,d,r,h1,hm,hr,hf,_,ht,_⟩ :=
    (typeF_iff_action G 0).mp (typeF_zero G)
  let L : ChartAction G d := ⟨r,h1,hm,hr,ht⟩
  exact Stage.typeF_of_finite_attach fun _ hn X hX =>
    factor (cw d c) (level_eq d c) (fun _ _ _ _ => chart_cont) ny fy L A hf ho hs hc hn X hX

theorem criterion_of_compression (hc : Compression) : CWActionCriterion :=
  fun _ _ _ _ _ _ c A m => action_of_compression hc c A m inferInstance (contractible_fills _)

end
end Schesler
