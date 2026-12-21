/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import ProductBase
public import ComparisonMaps
public import PrismCollar
public import ActionCriterion

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler.Compress
noncomputable section
open Prism

variable {G E Z X : Type} [Group G] [TopologicalSpace E] [T2Space E] [TopologicalSpace Z]
    [T2Space Z] [TopologicalSpace X]
    {d : CWComplex (univ : Set E)} {e : CWComplex (univ : Set Z)}
    {A : ChartAction G d} {B : ChartAction G e} {r : G → X → X}
    {k j n : ℕ}

theorem sk_empty (d : CWComplex (univ : Set E)) : sk d 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x h
  obtain ⟨m,hm,_⟩ := CWComplex.mem_skeletonLT_iff.mp h
  exact Nat.not_lt_zero _ (ENat.natCast_lt_natCast.mp hm)

theorem sk_succ (d : CWComplex (univ : Set E)) (k : ℕ) :
    sk d (k+1) = skeleton (univ : Set E) (k : ℕ∞) := by
  rw [sk,Nat.cast_succ]

theorem sk_le {l : ℕ} (h : k ≤ l) : sk d k ⊆ sk d l :=
  skeletonLT_mono (ENat.natCast_le_natCast.mpr h)

theorem sk_preserve (A : ChartAction G d) (g : G) (k : ℕ) :
    MapsTo (A.run g) (sk d k) (sk d k) := by
  cases k with
  | zero => rw [sk_empty]; exact mapsTo_empty _ _
  | succ k => rw [sk_succ]; exact A.maps_skeleton g k

theorem sk_change {f : E → Z}
    (p : ∀ n : ℕ, MapsTo f (skeleton (univ : Set E) (n : ℕ∞))
      (skeleton (univ : Set Z) (n : ℕ∞))) (k : ℕ) : MapsTo f (sk d k) (sk e k) := by
  cases k with
  | zero => rw [sk_empty]; exact mapsTo_empty _ _
  | succ k => rw [sk_succ,sk_succ]; exact p k

theorem Valid.pull {P : Type} [TopologicalSpace P] {f : Z → P → X}
    (hf : Valid e B k r f) (p : E → Z) (cp : Continuous p)
    (ep : ∀ g x, p (A.run g x) = B.run g (p x)) (sp : MapsTo p (sk d k) (sk e k)) :
    Valid d A k r (f ∘ p) := by
  refine ⟨hf.1.comp ((cp.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ hx => ⟨sp hx.1,mem_univ _⟩),?_⟩
  intro g z hz w
  rw [comp_apply,comp_apply,ep,hf.2 _ _ (sp hz)]

/-- Compress one factor to a finite-orbit model on each stabilizer.
The homotopy is shared by both layers of the extension. -/
structure RetractData (A : ChartAction G d) (B : ChartAction G e) where
  p : E → Z
  q : Z → E
  H : E → C(unitInterval,E)
  cp : Continuous p
  cq : Continuous q
  cH : Continuous H
  ep : ∀ g x, p (A.run g x) = B.run g (p x)
  eq : ∀ g x, q (B.run g x) = A.run g (q x)
  eH : ∀ g x t, H (A.run g x) t = A.run g (H x t)
  sp : ∀ k, MapsTo p (sk d k) (sk e k)
  sq : ∀ k, MapsTo q (sk e k) (sk d k)
  sH : ∀ k x, x ∈ sk d k → ∀ t, H x t ∈ sk d (k+1)
  start : ∀ x, H x 0 = x
  stop : ∀ x, H x 1 = q (p x)

theorem retract_exists [ContractibleSpace E] [ContractibleSpace Z]
    (fa : ∀ g x, A.run g x = x → g = 1) (fb : ∀ g x, B.run g x = x → g = 1) :
    Nonempty (RetractData A B) := by
  obtain ⟨p,cp,ep,sp⟩ := A.compare B fa
  obtain ⟨q,cq,eq,sq⟩ := B.compare A fb
  obtain ⟨H,cH,eH,hH,sH⟩ := A.shift fa (q ∘ p) (cq.comp cp)
    (fun g x => by simp only [comp_apply,ep,eq]) (fun m => (sq m).comp (sp m))
  refine ⟨⟨p,q,H,cp,cq,cH,ep,eq,eH,sk_change sp,sk_change sq,?_,
    fun x => (hH x).1,fun x => (hH x).2⟩⟩
  intro k x hx t
  cases k with
  | zero => rw [sk_empty] at hx; cases hx
  | succ k =>
    rw [sk_succ] at hx ⊢
    exact sH k x hx t

namespace RetractData

variable (R : RetractData A B)

def back (a : E → Rim j → X) (b : Z → Disk j → X) (x : E) :=
  collar (b (R.p x)) (fun w t => a (R.H x t) w)

omit [TopologicalSpace X] in
theorem back_inc (a : E → Rim j → X) (b : Z → Disk j → X) (x : E) (w : Rim j) :
    R.back a b x (inc w) = a x w := by
  rw [back,collar_boundary,R.start]

theorem back_valid {a : E → Rim j → X} {b : Z → Disk j → X}
    (ha : Valid d A (k+1) r a) (hb : Valid e B k r b)
    (h : ∀ z ∈ sk e k, ∀ w, b z (inc w) = a (R.q z) w) :
    Valid d A k r (R.back a b) := by
  constructor
  · let S := ↥(sk d k)
    let f (x : S) := b (R.p x.val)
    let H (x : S) (w : Rim j) (t : unitInterval) := a (R.H x.val t) w
    have cf : Continuous (fun z : S × Disk j => f z.1 z.2) :=
      hb.1.comp_continuous
        ((R.cp.comp (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)
        (fun z => ⟨R.sp _ z.1.property,mem_univ _⟩)
    have ch : Continuous (fun z : S × Rim j × unitInterval => H z.1 z.2.1 z.2.2) :=
      ha.1.comp_continuous
        (((R.cH.comp (continuous_subtypeVal.comp continuous_fst)).eval
          (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_snd))
        (fun z => ⟨R.sH _ _ z.1.property _,mem_univ _⟩)
    have eh (x : S) (w) : H x w 1 = f x (inc w) := by
      unfold H f
      rw [R.stop,h _ (R.sp _ x.property)]
    rw [continuousOn_iff_continuous_domRestrict]
    let T := ↥(sk d k ×ˢ (univ : Set (Disk j)))
    let ix (z : T) : S := ⟨z.val.1,z.property.1⟩
    have cx : Continuous ix := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
    have cy : Continuous (fun z : T => z.val.2) := continuous_snd.comp continuous_subtypeVal
    have hcom := (collar_continuous f H cf ch eh).comp (cx.prodMk cy)
    apply hcom.congr
    intro z
    rfl
  · intro g x hx w
    rw [back,back,collar_natural (r g),R.ep]
    have h1 : b (B.run g (R.p x)) = r g ∘ b (R.p x) :=
      funext (hb.2 g _ (R.sp _ hx))
    have h2 (v : Rim j) (t : unitInterval) :
        a (R.H (A.run g x) t) v = r g (a (R.H x t) v) := by
      rw [R.eH,ha.2 g _ (R.sH _ _ hx _)]
    simp only [h1,h2]

end RetractData

/-- No orbit finiteness assumption on the source. Instead the acting group
has type Fₖ, and we pull back the finite list of obstruction maps along
a comparison of free contractible complexes. -/
theorem local_compression (loc : LocalExtension) [ContractibleSpace E]
    (A : ChartAction G d) (hd : k+j = n+1)
    (fa : ∀ g x, A.run g x = x → g = 1) (hf : TypeF G k)
    (nx : Nonempty X) (fx : Fills n (univ : Set X) univ)
    (r : G → X → X) (r1 : ∀ x, r 1 x = x) (rm : ∀ g h x, r (g*h) x = r g (r h x))
    (rc : ∀ g, Continuous (r g))
    (a : E → Rim j → X) (ha : Valid d A (k+1) r a) :
    ∃ b : E → Disk j → X, Valid d A k r b ∧
      (∀ z ∈ sk d k, ∀ x, b z (inc x) = a z x) ∧
    ∃ (I : Type) (_ : Finite I) (f : I → Rim (n+1) → X), (∀ i, Continuous (f i)) ∧
    ∀ (W : Type) [TopologicalSpace W] (u : G → W → W),
      (∀ x, u 1 x = x) → (∀ g h x, u (g*h) x = u g (u h x)) → (∀ g, Continuous (u g)) →
      ∀ i : X → W, Continuous i → (∀ g x, i (r g x) = u g (i x)) →
      (∀ z, ∃ v : Disk (n+1) → W, Continuous v ∧
        ∀ x : Rim (n+1), v (inc x) = i (f z x)) →
      ∀ a' : E → Rim j → W, Valid d A (k+2) u a' →
      (∀ z ∈ sk d (k+1), ∀ x, a' z x = i (a z x)) →
      ∃ p : E → Disk j → W, Valid d A (k+1) u p ∧
        (∀ z ∈ sk d k, ∀ x, p z x = i (b z x)) ∧
        (∀ z ∈ sk d (k+1), ∀ x, p z (inc x) = a' z x) := by
  obtain ⟨Z,tZ,t2Z,cZ,e,l,h1,hm,hc,hfree,_,hcell,horbit⟩ := (typeF_iff_action _ _).mp hf
  let B : ChartAction G e := ⟨l,h1,hm,hc,hcell⟩
  obtain ⟨R⟩ := retract_exists (B:=B) fa hfree
  obtain ⟨b,hb,eb,I,inst,f,cf,ex⟩ := loc B k j n hd hfree (horbit _ le_rfl)
    nx fx r r1 rm rc _ (ha.pull R.q R.cq R.eq (R.sq _))
  refine ⟨R.back a b,R.back_valid ha hb eb,fun z _ => R.back_inc a b z,I,inst,f,cf,?_⟩
  intro W _ u u1 um uc i ci ei fill a' ha' ea'
  obtain ⟨p,hp,hpi,hpa⟩ := ex W u u1 um uc i ci ei fill
  have h (z) (hz : z ∈ sk e (k+1)) (w) : p z (inc w) = a' (R.q z) w :=
    (hpa z hz w).trans (ea' _ (R.sq _ hz) w).symm
  refine ⟨R.back a' p,R.back_valid ha' hp h,?_,fun z _ => R.back_inc a' p z⟩
  intro z hz x
  rw [RetractData.back,RetractData.back,collar_natural i]
  have hs : p (R.p z) = i ∘ b (R.p z) := funext (hpi _ (R.sp _ hz))
  have ht (v : Rim j) (t : unitInterval) :
      a' (R.H z t) v = i (a (R.H z t) v) := ea' _ (R.sH _ _ hz _) v
  simp only [hs,ht]

end
end Schesler.Compress
