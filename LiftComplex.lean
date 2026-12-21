/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution

@[expose] public section
open Finset Function
namespace Schesler

noncomputable section

/-- A simplex of the ordered flag complex on the vertices V.
The relation is tested in both directions, and simplices are already sorted. -/
abbrev FlagCell {V : Type} [LinearOrder V] (R : V → V → Prop) (n : ℕ) :=
  {a : Fin (n+1) ↪o V // ∀ i j, R (a i) (a j)}

namespace Circle.LiftComplex
open DyadicAction

def lifts : OrderAction T D where
  go g := g.val
  unit _ := rfl
  comp _ _ _ := rfl

/-- The flag complex consists of finite subsets in closed unit intervals.
Allowing equality permits the two endpoints of a period in the same simplex. -/
def near (x y : D) : Prop := x ≤ y + 1

theorem invariant (g : T) (x y : D) : near (g.val x) (g.val y) ↔ near x y := by
  unfold near
  rw [← g.property.1, g.val.le_iff_le]

abbrev Cell := FlagCell near

variable {n : ℕ}

def offset (s : Cell n) (i : Fin (n+1)) := s.val i - s.val 0

theorem offset_nneg (s : Cell n) (i : Fin (n+1)) : 0 ≤ offset s i :=
  sub_nonneg.mpr (s.val.monotone (Fin.zero_le _))

theorem offset_le (s : Cell n) (i : Fin (n+1)) : offset s i ≤ 1 :=
  sub_le_iff_le_add'.mpr (s.property i 0)

theorem offset_strict (s : Cell n) : StrictMono (offset s) :=
  fun _ _ h => sub_lt_sub_right (s.val.strictMono h) _

theorem offset_pos (s : Cell n) (i : Fin (n+1)) : 0 < offset s i ↔ 0 < i := by
  unfold offset
  rw [sub_pos, s.val.lt_iff_lt]

def spansPeriod (s : Cell n) : Prop := offset s (Fin.last n) = 1

theorem offset_one (s : Cell n) (i : Fin (n+1)) :
    offset s i = 1 ↔ i = Fin.last n ∧ spansPeriod s := by
  constructor
  · intro hi
    have h : spansPeriod s := le_antisymm (offset_le s _) (hi ▸
      (offset_strict s).monotone (Fin.le_last i))
    exact ⟨(offset_strict s).injective (hi.trans h.symm), h⟩
  · rintro ⟨rfl,h⟩
    exact h

/-- Exact orbit invariant. At most two orbits occur in each dimension. -/
theorem orbit_iff (s t : Cell n) :
    (∃ g : T, ∀ i, g.val (s.val i) = t.val i) ↔ (spansPeriod s ↔ spansPeriod t) := by
  constructor
  · rintro ⟨g,hg⟩
    unfold spansPeriod offset
    rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add', ← hg, ← hg, ← g.property.1]
    exact g.val.injective.eq_iff.symm
  intro h
  classical
  have h1 (i) : offset s i = 1 ↔ offset t i = 1 := by rw [offset_one,offset_one,h]
  let I := {i : Fin (n+1) // 0 < i ∧ offset s i ≠ 1}
  let x (i : I) : Points :=
    ⟨offset s i.val, (offset_pos _ _).mpr i.property.1,
     (offset_le _ _).lt_of_ne i.property.2⟩
  let y (i : I) : Points :=
    ⟨offset t i.val, (offset_pos _ _).mpr i.property.1,
     (offset_le _ _).lt_of_ne (mt (h1 _).mpr i.property.2)⟩
  obtain ⟨f,hf⟩ := interpolate x y (by
    intro i j
    exact (offset_strict s).le_iff_le.trans (offset_strict t).le_iff_le.symm)
  refine ⟨translate (t.val 0) * periodize f * translate (-(s.val 0)), fun i => ?_⟩
  change (periodize f).val (s.val i + -s.val 0) + t.val 0 = t.val i
  rw [← sub_eq_add_neg,←eq_sub_iff_add_eq]
  change (periodize f).val (offset s i) = offset t i
  rw [periodize_apply _ _ (offset_nneg s i) (offset_le s i)]
  by_cases hz : 0 < i
  · by_cases ho : offset s i = 1
    · rw [ho,(h1 i).mp ho,fixes_one]
    exact congrArg Subtype.val (hf ⟨i,hz,ho⟩)
  · have hi : i = 0 := le_antisymm (le_of_not_gt hz) (Fin.zero_le _)
    rw [hi,offset,offset,sub_self,sub_self,fixes_zero]

theorem few_cells (n : ℕ) : Few (fun s t : Cell n => ∃ g : T, ∀ i,
    lifts.go g (s.val i) = t.val i) := by
  classical
  let e := Fintype.equivFin Bool
  refine ⟨_,fun s => e (decide (spansPeriod s)),fun s t h => (orbit_iff s t).mpr ?_⟩
  simpa only [decide_eq_decide] using e.injective h

/-- Strict order rules out inversions, including for the two ends of a period. -/
theorem no_inversions (s : Cell n) (g : T)
    (h : ∀ i, ∃ j, g.val (s.val i) = s.val j) :
    ∀ i, g.val (s.val i) = s.val i := by
  let f := s.val.trans g.val.toOrderEmbedding
  have hf : Set.range f ⊆ Set.range s.val := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h i
    exact ⟨j,hj.symm⟩
  choose q hq using h
  have hinj : Injective q := by
    intro i j e
    apply f.injective
    change g.val (s.val i) = g.val (s.val j)
    rw [hq,hq,e]
  have hrev : Set.range s.val ⊆ Set.range f := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hinj j
    exact ⟨i,hq i⟩
  exact fun i => congrArg (fun e : Fin (n+1) ↪o D => e i)
    (OrderEmbedding.range_eq_iff.mp (Set.Subset.antisymm hf hrev))

/-- Interior positions, measured from the first lifted vertex. The other
endpoint, if present, adds no further constraint by periodicity. -/
def inner (s : Cell n) : Finset Points :=
  let I := {i : Fin (n+1) // 0 < offset s i ∧ offset s i < 1}
  univ.image (fun i : I => (⟨offset s i.val, i.property⟩ : Points))

def vertices (s : Cell n) : Finset D := univ.image s.val

theorem fixes_iff (s : Cell n) (g : T) :
    g ∈ keep lifts (vertices s) ↔ ∀ i, g.val (s.val i) = s.val i := by
  constructor
  · exact fun h i => h _ (mem_image_of_mem _ (mem_univ i))
  · intro h x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h i

def shifted (r : D) (f : F) := translate r * periodize f * translate (-r)

theorem shifted_apply (r : D) (f : F) (x : D) :
    (shifted r f).val x = (periodize f).val (x-r) + r := by
  rw [sub_eq_add_neg]
  rfl

theorem shifted_mul (r : D) (f h : F) : shifted r (f*h) = shifted r f * shifted r h := by
  apply t_ext
  intro x _ _
  change (shifted r (f*h)).val x = (shifted r f).val ((shifted r h).val x)
  rw [shifted_apply,shifted_apply,shifted_apply,add_sub_cancel_right,map_mul]
  rfl

theorem shifted_mem (s : Cell n) (f : F) :
    shifted (s.val 0) f ∈ keep lifts (vertices s) ↔ f ∈ keep action (inner s) := by
  rw [fixes_iff]
  have h (i) : (shifted (s.val 0) f).val (s.val i) = s.val i ↔
      f.val (offset s i) = offset s i := by
    rw [shifted_apply,← eq_sub_iff_add_eq]
    change (periodize f).val (offset s i) = offset s i ↔ _
    rw [periodize_apply _ _ (offset_nneg s i) (offset_le s i)]
  constructor
  · intro hp x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Subtype.ext ((h i.val).mp (hp _))
  · intro hp i
    apply (h i).mpr
    rcases (offset_nneg s i).eq_or_lt with h0 | h0
    · rw [← h0,fixes_zero]
    rcases (offset_le s i).eq_or_lt with h1 | h1
    · rw [h1,fixes_one]
    let x : Points := ⟨offset s i,h0,h1⟩
    have hx : x ∈ inner s := mem_image.mpr ⟨⟨i,h0,h1⟩, mem_univ _,rfl⟩
    exact congrArg Subtype.val (hp x hx)

def markMap (s : Cell n) : keep action (inner s) →* keep lifts (vertices s) :=
  MonoidHom.mk' (fun f => ⟨shifted (s.val 0) f.val, (shifted_mem _ _).mpr f.property⟩)
    (fun _ _ => Subtype.ext (shifted_mul _ _ _))

theorem markMap_bijective (s : Cell n) : Bijective (markMap s) := by
  constructor
  · intro f h e
    have he : shifted (s.val 0) f.val = shifted (s.val 0) h.val :=
      congrArg Subtype.val e
    apply Subtype.ext
    apply periodize_injective
    exact mul_left_cancel (mul_right_cancel he)
  intro t
  let r := s.val 0
  let u := translate (-r) * t.val * translate r
  have hu : u.val 0 = 0 := by
    change t.val.val (0+r) + -r = 0
    rw [zero_add,show t.val.val r = r from (fixes_iff s t.val).mp t.property 0,
        add_neg_cancel]
  obtain ⟨f,hf⟩ := periodize_range u hu
  have he : shifted r f = t.val := by
    apply t_ext
    intro x _ _
    rw [shifted_apply,hf]
    change t.val.val (x-r+r) + -r + r = _
    rw [sub_add_cancel,neg_add_cancel_right]
  exact ⟨⟨f, (shifted_mem s f).mp (he.symm ▸ t.property)⟩, Subtype.ext he⟩

/-- Unlike the point stabilizer on the circle, the lifted stabilizer has
no deck translation factor. -/
def stabilizer (s : Cell n) :
    keep lifts (vertices s) ≃* (Fin ((inner s).card + 1) → F) :=
  (MulEquiv.ofBijective (markMap s) (markMap_bijective s)).symm.trans
    (DyadicAction.stabilizer (inner s))

theorem stabilizers_all (hb : BrownInput) (s : Cell n) : AllF (keep lifts (vertices s)) := by
  intro m
  obtain ⟨Y,t,t2,conn,cw,hc,⟨y,⟨f⟩⟩,he⟩ := hb (inner s).card m
  exact ⟨Y,t,t2,conn,cw,hc,⟨y,⟨f.trans (stabilizer s).symm⟩⟩,he⟩

end Circle.LiftComplex

namespace FlagSpace

/- A geometric realization with the weak topology. Encode a probability
vector by integration against all real functions on vertices. Testing on
the indicators of the singletons recovers its individual coefficients.
Finite charts can use repeated vertices; only the positive support has
to be a simplex. This lets a single chart cross faces continuously. -/
variable {V : Type} (R : V → V → Prop)

def Weights {I : Type} [Fintype I] (a : I → V) :=
  {w : I → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ i j, w i ≠ 0 → w j ≠ 0 → R (a i) (a j)}

instance {I : Type} [Fintype I] (a : I → V) : TopologicalSpace (Weights R a) :=
  TopologicalSpace.induced (fun w : Weights R a => w.val) inferInstance

/-- Finite barycentric probability measures carried by a single face. -/
structure Realization where
  eval : (V → ℝ) → ℝ
  finite : ∃ (I : Type) (_ : Fintype I) (a : I → V) (w : Weights R a),
    eval = fun f => ∑ i, w.val i * f (a i)

def chart {I : Type} [Fintype I] (a : I → V) (w : Weights R a) : Realization R :=
  ⟨fun f => ∑ i, w.val i * f (a i),I,_,a,w,rfl⟩

instance : TopologicalSpace (Realization R) :=
  ⨆ (I : Type) (_ : Fintype I) (a : I → V), TopologicalSpace.coinduced (chart R a) inferInstance

variable {R} {I : Type} [Fintype I] {a : I → V}

theorem ext {x y : Realization R} (he : ∀ f, x.eval f = y.eval f) : x = y := by
  cases x
  cases y
  simpa using funext he

theorem chart_onto (x : Realization R) :
    ∃ (J : Type) (_ : Fintype J) (b : J → V) (w : Weights R b), chart R b w = x := by
  obtain ⟨J,j,b,w,h⟩ := x.finite
  exact ⟨J,j,b,w,ext (congrFun h.symm)⟩

theorem continuous_chart : Continuous (chart R a) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup_of_le I (le_iSup_of_le ‹Fintype I› (le_iSup_of_le a le_rfl))

theorem continuous_val (i : I) : Continuous fun w : Weights R a => w.val i :=
  (continuous_apply i).comp continuous_induced_dom

theorem continuous_out {Y : Type} [TopologicalSpace Y] {g : Realization R → Y}
    (h : ∀ (J : Type) [Fintype J] (b : J → V), Continuous (g ∘ chart R b)) :
    Continuous g := by
  refine continuous_iSup_dom.mpr (fun J => ?_)
  refine continuous_iSup_dom.mpr (fun inst => ?_)
  exact continuous_iSup_dom.mpr fun b => continuous_coinduced_dom.mpr (h J b)

instance : T2Space (Realization R) := by
  apply T2Space.of_injective_continuous (f := Realization.eval)
  · exact fun _ _ h => ext (congrFun h)
  apply continuous_out
  intro J _ b
  apply continuous_pi
  intro f
  exact continuous_finsetSum _ fun i _ => (continuous_val i).mul continuous_const

def vertex (x : V) (h : R x x) : Realization R :=
  chart R (fun _ : Unit => x) ⟨fun _ => 1,fun _ => zero_le_one,by simp,fun _ _ _ _ => h⟩

theorem vertex_apply (x : V) (h : R x x) (f : V → ℝ) : (vertex x h).eval f = f x := by
  simp [vertex,chart]

theorem continuous_param {X : Type} [TopologicalSpace X] {g : X → Weights R a}
    (h : ∀ i, Continuous fun x => (g x).val i) : Continuous g :=
  continuous_induced_rng.mpr (continuous_pi h)

/-- Continuity can be checked on chart cylinders, with no local finiteness assumption. -/
theorem continuous_move {Y : Type} [TopologicalSpace Y] (g : unitInterval → Realization R → Y)
    (h : ∀ (J : Type) [Fintype J] (b : J → V),
      Continuous fun z : Weights R b × unitInterval => g z.2 (chart R b z.1)) :
    Continuous (fun z : unitInterval × Realization R => g z.1 z.2) := by
  have fiber (x : Realization R) : Continuous fun t => g t x := by
    obtain ⟨J,j,b,w,rfl⟩ := chart_onto x
    exact (h J b).comp (continuous_const.prodMk continuous_id)
  let F : Realization R → C(unitInterval,Y) := fun x => ⟨_,fiber x⟩
  have hF : Continuous F := by
    apply continuous_out
    intro J _ b
    exact (ContinuousMap.curry ⟨_,h J b⟩).continuous
  exact (hF.comp continuous_snd).eval continuous_fst

end FlagSpace

namespace Circle.LiftComplex
open DyadicAction FlagSpace

/-- Clip to an increasing sequence of finite-radius windows. Successive
window maps are contiguous, including when both extremes are vertices. -/
def clip (n : ℕ) (x : D) : D := max (-(n:D)) (min n x)

theorem clip_zero (x : D) : clip 0 x = 0 := by
  unfold clip
  rw [Nat.cast_zero,neg_zero,max_eq_left (min_le_left _ _)]

theorem clip_fixed {x : D} {n : ℕ} (h : |x| ≤ (n:D)) : clip n x = x := by
  rw [clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem contiguous {x y : D} (h : near x y) {n m : ℕ} (hn : n ≤ m+1) (hm : m ≤ n+1) :
    near (clip n x) (clip m y) := by
  have a : (n:D) ≤ m+1 := by exact_mod_cast hn
  have b : (m:D) ≤ n+1 := by exact_mod_cast hm
  unfold near clip
  apply max_le
  · have hc := le_max_left (-(m:D)) (min (m:D) y)
    linarith
  have hd := le_max_right (-(m:D)) (min (m:D) y)
  rcases le_total (m:D) y with hy|hy
  · exact (min_le_left (n:D) x).trans (a.trans (add_le_add_left ((min_eq_left hy).ge.trans hd) 1))
  exact (min_le_right (n:D) x).trans (LE.le.trans h (add_le_add_left ((min_eq_right hy).ge.trans hd) 1))

/-- At time t the cumulative weight through radius n is ramp (n+1) t.
The interpolation from window (n+1) to n uses [1/(n+2),1/(n+1)]. -/
def ramp : ℕ → unitInterval → ℝ
  | 0, _ => 0
  | n+1, t => max 0 (min 1 (((n:ℝ) + 1) * (((n:ℝ) + 2) * t.val - 1)))

theorem ramp_continuous (n : ℕ) : Continuous (ramp n) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    exact continuous_const.max (continuous_const.min (continuous_const.mul
      ((continuous_const.mul continuous_subtypeVal).sub continuous_const)))

theorem ramp_bounds (n : ℕ) (t : unitInterval) : 0 ≤ ramp n t ∧ ramp n t ≤ 1 := by
  cases n with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ n => exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_zero (n : ℕ) : ramp n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [ramp, max_eq_left]
    exact (min_le_right _ _).trans (by simp; linarith [(Nat.cast_nonneg (α := ℝ) n)])

theorem ramp_start (t : unitInterval) (n : ℕ) (h : 1 ≤ ((n : ℝ) + 1)*t.val) :
    ramp (n+1) t = 1 := by
  rw [ramp,min_eq_left, max_eq_right zero_le_one]
  have hh := mul_le_mul_of_nonneg_left h (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    0 ≤ (n:ℝ) + 2)
  linarith

theorem ramp_one (n : ℕ) : ramp (n+1) 1 = 1 :=
  ramp_start _ n (by simp)

theorem ramp_saturation (n : ℕ) (t : unitInterval) (hn : ramp n t ≠ 0) :
    ramp (n+1) t = 1 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    apply ramp_start
    rw [Nat.cast_succ]
    by_contra! h
    apply hn
    rw [ramp,max_eq_left]
    exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))

theorem ramp_mono (t : unitInterval) : Monotone (fun n => ramp n t) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : ramp n t = 0
  · exact hn.symm ▸ (ramp_bounds (n+1) t).1
  rw [ramp_saturation n t hn]
  exact (ramp_bounds n t).2

def cut (N k : ℕ) (t : unitInterval) : ℝ := if k ≤ N then ramp k t else 1

def coeff (N k : ℕ) (t : unitInterval) := cut N (k+1) t - cut N k t

theorem coeff_continuous (N k : ℕ) : Continuous (coeff N k) := by
  have h (i : ℕ) : Continuous (cut N i) := by
    by_cases hi : i ≤ N
    · simpa [cut,hi,show cut N i = ramp i from funext fun t => ite_eq_left hi] using ramp_continuous i
    · exact (show cut N i = fun _ => 1 from funext fun t => ite_eq_right hi).symm ▸ continuous_const
  exact (h _).sub (h _)

theorem coeff_nonneg (N k : ℕ) (t : unitInterval) : 0 ≤ coeff N k t := by
  apply sub_nonneg.mpr
  unfold cut
  split_ifs with h h' h'
  · exact ramp_mono t k.le_succ
  · exact (ramp_bounds k t).2
  · omega
  · exact le_rfl

theorem coeff_sum (N : ℕ) (t : unitInterval) :
    ∑ k : Fin (N+1), coeff N k t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => coeff N k t),
      show (fun k => coeff N k t) = (fun k => cut N (k+1) t - cut N k t) from rfl,
      sum_range_sub (fun k => cut N k t)]
  simp [cut,ramp]

theorem coeff_adj {N i j : ℕ} {t : unitInterval} (hi : coeff N i t ≠ 0)
    (hj : coeff N j t ≠ 0) : i ≤ j+1 := by
  by_contra! h
  have hN : i ≤ N := by
    by_contra! he
    exact hi (by simp [coeff,cut,he.not_ge,show ¬ i+1 ≤ N by omega])
  have hj' : ramp (j+1) t ≠ 0 := by
    intro he
    have hx : ramp j t = 0 := le_antisymm ((ramp_mono t j.le_succ).trans he.le)
      (ramp_bounds j t).1
    exact hj (by simp [coeff,cut,show j+1 ≤ N by omega,show j ≤ N by omega,he,hx])
  have hs (k : ℕ) (hk : j+1 < k) : cut N k t = 1 := by
    unfold cut
    split
    · exact le_antisymm (ramp_bounds k t).2
        ((ramp_saturation _ t hj').ge.trans (ramp_mono t hk))
    · rfl
  exact hi (sub_eq_zero.mpr ((hs (i+1) (by omega)).trans (hs i h).symm))

/-- Integral of a test function against the moving image of one vertex.
Increasing N leaves the value unchanged once the window contains x. -/
def mix (N : ℕ) (t : unitInterval) (f : D → ℝ) (x : D) :=
  ∑ k : Fin (N+1), coeff N k t * f (clip k x)

theorem mix_expand (N : ℕ) (t : unitInterval) (f : D → ℝ) (x : D) :
    mix N t f x =
      ∑ k ∈ range N, (ramp (k+1) t - ramp k t) * f (clip k x) +
      (1 - ramp N t) * f (clip N x) := by
  unfold mix
  rw [Fin.sum_univ_eq_sum_range (fun k => coeff N k t * f (clip k x)),sum_range_succ]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro k hk
    simp [coeff,cut,(mem_range.mp hk).le,show k+1 ≤ N from mem_range.mp hk]
  · simp [coeff,cut]

theorem mix_stable {m n : ℕ} {x : D} (t : unitInterval) (f : D → ℝ)
    (hx : |x| ≤ (m:D)) (hm : m ≤ n) : mix n t f x = mix m t f x := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [← ih,mix_expand,mix_expand,sum_range_succ,
      clip_fixed (hx.trans (Nat.cast_le.mpr h)),
      clip_fixed (hx.trans (Nat.cast_le.mpr (Nat.le_succ_of_le h)))]
    ring

theorem bound (x : D) : ∃ n : ℕ, |x| ≤ (n:D) := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((|x| : D) : ℚ)
  refine ⟨n,?_⟩
  change ((|x| : D) : ℚ) ≤ ((n:D) : ℚ)
  rwa [Subring.coe_natCast]

theorem bound_all {I : Type} [Fintype I] (a : I → D) :
    ∃ N : ℕ, ∀ i, |a i| ≤ (N:D) := by
  choose n hn using fun i => bound (a i)
  obtain ⟨N,hN⟩ := (Set.finite_range n).bddAbove
  exact ⟨N,fun i => (hn i).trans (Nat.cast_le.mpr (hN ⟨i,rfl⟩))⟩

def shiftTest (t : unitInterval) (f : D → ℝ) (x : D) :=
  mix (Classical.choose (bound x)) t f x

theorem shiftTest_eq {N : ℕ} {x : D} (t : unitInterval) (f : D → ℝ) (hx : |x| ≤ (N:D)) :
    shiftTest t f x = mix N t f x := by
  unfold shiftTest
  rcases le_total (Classical.choose (bound x)) N with h|h
  · exact (mix_stable t f (Classical.choose_spec (bound x)) h).symm
  exact mix_stable t f hx h

theorem shiftTest_zero (f : D → ℝ) : shiftTest 0 f = f := by
  funext x
  obtain ⟨N,h⟩ := bound x
  rw [shiftTest_eq _ _ h,mix_expand]
  simp [ramp_zero,clip_fixed h]

theorem shiftTest_one (f : D → ℝ) : shiftTest 1 f = fun _ => f 0 := by
  funext x
  obtain ⟨N,h⟩ := bound x
  rw [shiftTest_eq _ _ h,mix_expand]
  cases N with
  | zero => simp [ramp,clip_zero]
  | succ n =>
    rw [sum_range_succ']
    simp only [ramp_one,show ramp 0 1 = 0 from rfl,clip_zero]
    simp

variable {I : Type} [Fintype I] {a : I → D}

def wall (a : I → D) (N : ℕ) (z : I × Fin (N+1)) : D := clip z.2 (a z.1)

/-- The whole motion on a finite chart factors through another finite chart. -/
def moveWeights (N : ℕ) (w : Weights near a) (t : unitInterval) :
    Weights near (wall a N) := by
  refine ⟨fun p => w.val p.1 * coeff N p.2 t, ?_, ?_, ?_⟩
  · exact fun _ => mul_nonneg (w.property.1 _) (coeff_nonneg _ _ _)
  · rw [Fintype.sum_prod_type]
    simp only [←mul_sum,coeff_sum,mul_one]
    exact w.property.2.1
  · intro i j hi hj
    have h := w.property.2.2 i.1 j.1 (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj)
    exact contiguous h (coeff_adj (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj))
      (coeff_adj (right_ne_zero_of_mul hj) (right_ne_zero_of_mul hi))

theorem moving_chart {N : ℕ} (h : ∀ i, |a i| ≤ (N:D)) (w : Weights near a)
    (t : unitInterval) (f : D → ℝ) :
    (chart near (wall a N) (moveWeights N w t)).eval f =
      (chart near a w).eval (shiftTest t f) := by
  change ∑ p : I × Fin (N+1), w.val p.1 * coeff N p.2 t * f (clip p.2 (a p.1)) =
      ∑ i, w.val i * shiftTest t f (a i)
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [shiftTest_eq t f (h i),mix,mul_sum]
  simp only [mul_assoc]

theorem moving_exists (t : unitInterval) (x : Realization near) :
    ∃ y : Realization near, ∀ f, y.eval f = x.eval (shiftTest t f) := by
  obtain ⟨J,_,b,w,rfl⟩ := chart_onto x
  obtain ⟨N,h⟩ := bound_all b
  exact ⟨_,moving_chart h w t⟩

def motion (t : unitInterval) (x : Realization near) :=
  Classical.choose (moving_exists t x)

theorem motion_val (t : unitInterval) (x : Realization near) :
    ∀ f, (motion t x).eval f = x.eval (shiftTest t f) :=
  Classical.choose_spec (moving_exists t x)

theorem motion_continuous : Continuous (fun z : unitInterval × Realization near =>
    motion z.1 z.2) := by
  apply continuous_move motion
  intro J _ b
  obtain ⟨N,h⟩ := bound_all b
  let g (z : Weights near b × unitInterval) := moveWeights N z.1 z.2
  have hg : Continuous g := by
    apply continuous_param
    intro p
    exact ((continuous_val p.1).comp continuous_fst).mul
      ((coeff_continuous N p.2).comp continuous_snd)
  apply (continuous_chart.comp hg).congr
  intro z
  exact FlagSpace.ext fun f => (moving_chart h z.1 z.2 f).trans (motion_val _ _ f).symm

/-- Contractibility holds in the actual weak topology, even though the
ordered complex is infinite dimensional and not locally finite. -/
theorem contractible : ContractibleSpace (Realization near) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  have h0 : near 0 0 := by simp [near]
  refine ⟨vertex 0 h0,⟨⟨⟨_,motion_continuous⟩,?_,?_⟩⟩⟩
  · intro x
    apply FlagSpace.ext
    intro f
    exact (motion_val 0 x f).trans (congrArg x.eval (shiftTest_zero f))
  · intro x
    apply FlagSpace.ext
    intro f
    change (motion 1 x).eval f = (vertex 0 h0).eval f
    rw [motion_val,shiftTest_one,vertex_apply]
    obtain ⟨J,_,b,w,rfl⟩ := chart_onto x
    change ∑ i, w.val i * f 0 = f 0
    rw [←sum_mul,w.property.2.1,one_mul]

end Circle.LiftComplex

namespace FlagSpace

variable {U V : Type} [Group U] [LinearOrder V] (A : OrderAction U V) {R : V → V → Prop}
    (hR : ∀ g x y, R (A.go g x) (A.go g y) ↔ R x y)

def reweight (g : U) {I : Type} [Fintype I] (a : I → V) (w : Weights R a) :
    Weights R (A.go g ∘ a) :=
  ⟨w.val,w.property.1,w.property.2.1,fun i j hi hj =>
    (hR _ _ _).mpr (w.property.2.2 i j hi hj)⟩

def move (g : U) (x : Realization R) : Realization R where
  eval f := x.eval (f ∘ A.go g)
  finite := by
    obtain ⟨I,_,a,w,rfl⟩ := chart_onto x
    exact ⟨I,_,_,reweight A hR g a w,rfl⟩

theorem move_one (x : Realization R) : move A hR 1 x = x :=
  ext fun _ => congrArg x.eval (funext fun _ => congrArg _ (A.unit _))

theorem move_mul (g h : U) (x : Realization R) :
    move A hR (g*h) x = move A hR g (move A hR h x) :=
  ext fun _ => congrArg x.eval (funext fun _ => congrArg _ (A.comp _ _ _))

theorem move_continuous (g : U) : Continuous (move A hR g) := by
  apply continuous_out
  intro I _ a
  exact continuous_chart.comp (continuous_param (g := reweight A hR g a)
    fun _ => continuous_val _)

def moveCell (g : U) {n : ℕ} (s : FlagCell R n) : FlagCell R n :=
  ⟨s.val.trans (A.go g).toOrderEmbedding,fun i j => (hR _ _ _).mpr (s.property i j)⟩

end FlagSpace

namespace FlagSpace

open Metric

/- The radial chart for an ordered simplex. For a vector x in the closed
unit cube, prepend a zero and shift all coordinates so the least entry is
1 − ‖x‖, then divide by the sum. The inverse uses the differences from
the first entry and a single positive scale. -/
namespace Cube
variable {n : ℕ}

def entries (x : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons 0 x
def diff (u : Fin (n+1) → ℝ) (i : Fin n) := u i.succ - u 0
def low (u : Fin (n+1) → ℝ) := univ.inf' univ_nonempty u
def raw (x : Fin n → ℝ) (i : Fin (n+1)) := entries x i - low (entries x) + (1 - ‖x‖)
def mass (x : Fin n → ℝ) := ∑ i, raw x i
def bary (x : Fin n → ℝ) := (mass x)⁻¹ • raw x
def scale (u : Fin (n+1) → ℝ) := low u + ‖diff u‖
def decode (u : Fin (n+1) → ℝ) := (scale u)⁻¹ • diff u

theorem low_le (u : Fin (n+1) → ℝ) (i : Fin (n+1)) : low u ≤ u i :=
  inf'_le _ (mem_univ _)

theorem low_attained (u : Fin (n+1) → ℝ) : ∃ i, low u = u i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty u
  exact ⟨i,hi⟩

theorem low_eq {u : Fin (n+1) → ℝ} {r : ℝ} (hle : ∀ i, r ≤ u i) (he : ∃ i, r = u i) :
    low u = r := by
  obtain ⟨i,hi⟩ := he
  exact le_antisymm ((low_le u i).trans hi.ge) (le_inf' _ _ fun j _ => hle j)

theorem low_smul {r : ℝ} (hr : 0 ≤ r) (u : Fin (n+1) → ℝ) : low (r • u) = r * low u := by
  apply low_eq
  · exact fun i => mul_le_mul_of_nonneg_left (low_le _ _) hr
  obtain ⟨i,hi⟩ := low_attained u
  exact ⟨i,congrArg (r * ·) hi⟩

theorem diff_smul (r : ℝ) (u : Fin (n+1) → ℝ) : diff (r • u) = r • diff u := by
  funext i
  simp [diff,mul_sub]

theorem scale_smul {r : ℝ} (hr : 0 ≤ r) (u : Fin (n+1) → ℝ) :
    scale (r • u) = r * scale u := by
  rw [scale,diff_smul,low_smul hr,norm_smul_of_nonneg hr,scale,mul_add]

theorem diff_raw (x : Fin n → ℝ) : diff (raw x) = x := by
  funext i
  simp [diff,raw,entries]

theorem low_raw (x : Fin n → ℝ) : low (raw x) = 1 - ‖x‖ := by
  apply low_eq
  · intro i
    exact le_add_of_nonneg_left (sub_nonneg.mpr (low_le _ _))
  obtain ⟨i,hi⟩ := low_attained (entries x)
  exact ⟨i,by rw [raw,hi,sub_self,zero_add]⟩

theorem scale_raw (x : Fin n → ℝ) : scale (raw x) = 1 := by
  rw [scale,diff_raw,low_raw,sub_add_cancel]

theorem raw_nonneg {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) (i) : 0 ≤ raw x i :=
  (sub_nonneg.mpr hx).trans ((low_raw x).ge.trans (low_le _ _))

theorem mass_pos {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) : 0 < mass x := by
  apply sum_pos' (fun i _ => raw_nonneg hx i)
  by_contra! he
  have heq : raw x = 0 := funext fun i => le_antisymm (he i (mem_univ i)) (raw_nonneg hx i)
  have h := scale_raw x
  rw [heq,scale,show diff (0 : Fin (n+1) → ℝ) = 0 from by ext; simp [diff],
    norm_zero,add_zero] at h
  exact zero_lt_one.not_ge (h.ge.trans (low_le _ 0))

theorem bary_nonneg {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) (i) : 0 ≤ bary x i :=
  mul_nonneg (inv_pos.mpr (mass_pos hx)).le (raw_nonneg hx i)

theorem bary_pos {x : Fin n → ℝ} (hx : ‖x‖ < 1) (i) : 0 < bary x i :=
  mul_pos (inv_pos.mpr (mass_pos hx.le)) ((sub_pos.mpr hx).trans_le
    ((low_raw x).ge.trans (low_le _ _)))

theorem bary_sum {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) : ∑ i, bary x i = 1 := by
  change ∑ i, (mass x)⁻¹ * raw x i = 1
  rw [←mul_sum]
  exact inv_mul_cancel₀ (mass_pos hx).ne'

theorem bary_boundary {x : Fin n → ℝ} (hx : ‖x‖ = 1) : ∃ i, bary x i = 0 := by
  obtain ⟨i,hi⟩ := low_attained (raw x)
  refine ⟨i,?_⟩
  change (mass x)⁻¹ * raw x i = 0
  rw [←hi,low_raw,hx,sub_self,mul_zero]

theorem decode_bary {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) : decode (bary x) = x := by
  rw [decode,bary,scale_smul (inv_pos.mpr (mass_pos hx)).le,scale_raw,mul_one,inv_inv,
      diff_smul,diff_raw,smul_smul,mul_inv_cancel₀ (mass_pos hx).ne',one_smul]

theorem reconstruct (u : Fin (n+1) → ℝ) (i) :
    entries (diff u) i = u i - u 0 := by
  cases i using Fin.cases with
  | zero => simp [entries]
  | succ i => simp [entries,diff]

theorem low_decode {u : Fin (n+1) → ℝ} (hu : 0 < scale u) :
    low (entries (decode u)) = (scale u)⁻¹ * (low u - u 0) := by
  have he (i) : entries (decode u) i = (scale u)⁻¹ * (u i - u 0) := by
    cases i using Fin.cases with
    | zero => simp [entries]
    | succ i => simp [entries,decode,diff]
  apply low_eq
  · intro i
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (low_le _ _) _) (inv_pos.mpr hu).le
  obtain ⟨i,hi⟩ := low_attained u
  exact ⟨i,by rw [he,hi]⟩

theorem raw_decode {u : Fin (n+1) → ℝ} (hu : 0 < scale u) (i) :
    raw (decode u) i = (scale u)⁻¹ * u i := by
  have he : entries (decode u) i = (scale u)⁻¹ * (u i - u 0) := by
    cases i using Fin.cases with
    | zero => simp [entries]
    | succ i => simp [entries,decode,diff]
  have hs : (scale u)⁻¹ * (low u + ‖diff u‖) = 1 := inv_mul_cancel₀ hu.ne'
  rw [raw,he,low_decode hu,decode,norm_smul_of_nonneg (inv_pos.mpr hu).le,←hs]
  ring

theorem bary_decode {u : Fin (n+1) → ℝ} (hu : 0 < scale u) (hs : ∑ i, u i = 1) :
    bary (decode u) = u := by
  have hm : mass (decode u) = (scale u)⁻¹ := by
    simp only [mass,raw_decode hu,←mul_sum,hs,mul_one]
  funext i
  change (mass (decode u))⁻¹ * raw (decode u) i = u i
  rw [hm,inv_inv,raw_decode hu,←mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]

theorem norm_decode_lt {u : Fin (n+1) → ℝ} (hu : 0 < low u) :
    ‖decode u‖ < 1 := by
  have hp : 0 < scale u := add_pos_of_pos_of_nonneg hu (norm_nonneg _)
  rw [decode,norm_smul_of_nonneg (inv_pos.mpr hp).le]
  exact (mul_lt_mul_of_pos_left (show ‖diff u‖ < scale u from lt_add_of_pos_left _ hu)
    (inv_pos.mpr hp)).trans_eq (inv_mul_cancel₀ hp.ne')

theorem low_pos {u : Fin (n+1) → ℝ} (hu : ∀ i, 0 < u i) : 0 < low u := by
  obtain ⟨i,h⟩ := low_attained u
  exact h.symm ▸ hu i

theorem low_continuous : Continuous (low (n:=n)) :=
  Continuous.finset_inf'_apply univ_nonempty (fun i _ => continuous_apply i)

theorem entries_continuous : Continuous (entries (n:=n)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact continuous_apply i

theorem raw_continuous (i : Fin (n+1)) : Continuous fun x => raw x i :=
  (((continuous_apply i).comp entries_continuous).sub
    (low_continuous.comp entries_continuous)).add (continuous_const.sub continuous_norm)

theorem mass_continuous : Continuous (mass (n:=n)) :=
  continuous_finsetSum _ fun i _ => raw_continuous i

theorem decode_continuous : ContinuousOn (decode (n:=n)) {u | 0 < scale u} := by
  have hd : Continuous (diff (n:=n)) :=
    continuous_pi fun i => (continuous_apply i.succ).sub (continuous_apply 0)
  have hs : Continuous (scale (n:=n)) := low_continuous.add hd.norm
  exact (hs.continuousOn.inv₀ (fun x (hx : 0 < scale x) => hx.ne')).smul hd.continuousOn

end Cube

variable {V : Type} [LinearOrder V] {R : V → V → Prop}
    {I : Type} [Fintype I] {a : I → V} {n : ℕ}

def coeff (x : Realization R) (v : V) := x.eval (fun u => if u = v then 1 else 0)

theorem coeff_chart (w : Weights R a) (v : V) :
    coeff (chart R a w) v = ∑ i ∈ univ.filter (fun i => a i = v), w.val i := by
  simp [coeff,chart,sum_filter]

theorem coeff_continuous (v : V) : Continuous fun x : Realization R => coeff x v := by
  apply continuous_out
  intro J _ b
  simp only [comp_def,coeff_chart]
  exact continuous_finsetSum _ fun _ _ => continuous_val _

theorem coeff_nonneg (x : Realization R) (v : V) : 0 ≤ coeff x v := by
  obtain ⟨J,_,b,w,rfl⟩ := chart_onto x
  rw [coeff_chart]
  exact sum_nonneg fun j _ => w.property.1 j

theorem coeff_source (w : Weights R a) {v : V} (h : coeff (chart R a w) v ≠ 0) :
    ∃ i, a i = v ∧ w.val i ≠ 0 := by
  rw [coeff_chart] at h
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,(mem_filter.mp hi).2,hne⟩

theorem coeff_pair (x : Realization R) {u v : V} (hu : coeff x u ≠ 0)
    (hv : coeff x v ≠ 0) : R u v := by
  obtain ⟨J,_,b,w,rfl⟩ := chart_onto x
  obtain ⟨i,rfl,hi⟩ := coeff_source w hu
  obtain ⟨j,rfl,hj⟩ := coeff_source w hv
  exact w.property.2.2 i j hi hj

theorem coeff_at (w : Weights R a) (ha : Injective a) (i : I) :
    coeff (chart R a w) (a i) = w.val i := by
  rw [coeff_chart]
  refine sum_eq_single_of_mem i ?_ ?_
  · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact fun _ hj hne => (hne (ha (mem_filter.mp hj).2)).elim

theorem supp_finite (x : Realization R) : {v | coeff x v ≠ 0}.Finite := by
  obtain ⟨J,_,b,w,rfl⟩ := chart_onto x
  apply (Set.finite_range b).subset
  intro v hv
  obtain ⟨i,h,_⟩ := coeff_source w hv
  exact ⟨i,h⟩

def supp (x : Realization R) := (supp_finite x).toFinset

theorem mem_supp (x : Realization R) (v : V) : v ∈ supp x ↔ coeff x v ≠ 0 :=
  (supp_finite x).mem_toFinset

theorem supp_chart (w : Weights R a) : supp (chart R a w) ⊆ univ.image a := by
  intro v hv
  obtain ⟨i,h,_⟩ := coeff_source w ((mem_supp _ _).mp hv)
  exact mem_image.mpr ⟨i,mem_univ _,h⟩

theorem eval_supp (x : Realization R) (f : V → ℝ) :
    ∑ v ∈ supp x, coeff x v * f v = x.eval f := by
  obtain ⟨J,_,b,w,rfl⟩ := chart_onto x
  rw [sum_subset (supp_chart w) (by
    intro v _ hv
    rw [not_iff_not.mpr (mem_supp _ _), not_ne_iff] at hv
    rw [hv,zero_mul])]
  apply sum_image' (fun i => w.val i * f (b i))
  intro i _
  rw [coeff_chart,sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem sum_supp (x : Realization R) : ∑ v ∈ supp x, coeff x v = 1 := by
  have h := eval_supp x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  obtain ⟨J,_,b,w,rfl⟩ := chart_onto x
  simpa [chart] using w.property.2.1

def face (s : FlagCell R n) := univ.image s.val

theorem card_face (s : FlagCell R n) : (face s).card = n+1 := by
  rw [face,card_image_of_injective _ s.val.injective,card_univ,Fintype.card_fin]

theorem face_injective : Injective (fun z : Σ k, FlagCell R k => face z.2) := by
  rintro ⟨n,s⟩ ⟨m,t⟩ (h : face s = face t)
  have he : n = m := Nat.succ.inj ((card_face s).symm.trans
    ((congrArg Finset.card h).trans (card_face t)))
  subst m
  have h' : Set.range s.val = Set.range t.val := by
    simpa [face] using congrArg (fun a : Finset V => (a : Set V)) h
  exact congrArg (Sigma.mk n) (Subtype.ext (OrderEmbedding.range_eq_iff.mp h'))

theorem faces_finite (s : Finset V) :
    {z : Σ k, FlagCell R k | face z.2 ⊆ s}.Finite := by
  exact Set.Finite.of_injOn (fun _ h => mem_powerset.mpr h)
    (face_injective.injOn) s.powerset.finite_toSet

theorem faces_finite_dim (s : Finset V) (k : ℕ) :
    {t : FlagCell R k | face t ⊆ s}.Finite := by
  exact Set.Finite.of_injOn (fun _ h => mem_powerset.mpr h)
    (show Injective (fun t : FlagCell R k => face t) from
      fun s t h => by
        have he : Sigma.mk k s = Sigma.mk k t := face_injective h
        exact Sigma.mk.inj_iff.mp he |>.2 |> eq_of_heq).injOn s.powerset.finite_toSet

open Cube

def diskWeights (s : FlagCell R n) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) : Weights R s.val :=
  ⟨bary x,bary_nonneg hx,bary_sum hx,fun i j _ _ => s.property i j⟩

def disk (s : FlagCell R n) (x : Fin n → ℝ) : Realization R :=
  if hx : ‖x‖ ≤ 1 then chart R s.val (diskWeights s x hx)
  else vertex (s.val 0) (s.property 0 0)

theorem disk_eq (s : FlagCell R n) {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) :
    disk s x = chart R s.val (diskWeights s x hx) := dite_eq_left hx

theorem disk_eval (s : FlagCell R n) {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) (f : V → ℝ) :
    (disk s x).eval f = ∑ i, bary x i * f (s.val i) := by
  rw [disk_eq s hx]
  rfl

theorem disk_continuous (s : FlagCell R n) : ContinuousOn (disk s) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f (z : ↥(closedBall (0 : Fin n → ℝ) 1)) :=
    diskWeights s z.val (mem_closedBall_zero_iff.mp z.property)
  have hf : Continuous f := by
    apply continuous_param
    intro i
    have hd : Continuous fun z : ↥(closedBall (0 : Fin n → ℝ) 1) => (mass z.val)⁻¹ :=
      (mass_continuous.comp continuous_subtypeVal).inv₀ fun z =>
        (mass_pos (mem_closedBall_zero_iff.mp z.property)).ne'
    exact hd.mul ((raw_continuous i).comp continuous_subtypeVal)
  apply (continuous_chart.comp hf).congr
  intro z
  exact (disk_eq s (mem_closedBall_zero_iff.mp z.property)).symm

def readFace (s : FlagCell R n) (y : Realization R) (i : Fin (n+1)) := coeff y (s.val i)

theorem read_disk (s : FlagCell R n) {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) :
    readFace s (disk s x) = bary x := by
  rw [disk_eq s hx]
  exact funext fun i => coeff_at _ s.val.injective i

theorem supp_disk_sub (s : FlagCell R n) {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) :
    supp (disk s x) ⊆ face s := by
  rw [disk_eq s hx]
  exact supp_chart _

theorem supp_disk (s : FlagCell R n) {x : Fin n → ℝ} (hx : ‖x‖ < 1) :
    supp (disk s x) = face s := by
  apply Subset.antisymm (supp_disk_sub s hx.le)
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  rw [mem_supp]
  change readFace s (disk s x) i ≠ 0
  rw [read_disk s hx.le]
  exact (bary_pos hx i).ne'

theorem supp_boundary (s : FlagCell R n) {x : Fin n → ℝ} (hx : ‖x‖ = 1) :
    supp (disk s x) ⊂ face s := by
  apply (ssubset_iff_of_subset (supp_disk_sub s hx.le)).mpr
  obtain ⟨i,hi⟩ := bary_boundary hx
  refine ⟨s.val i,mem_image_of_mem _ (mem_univ i),?_⟩
  rw [mem_supp,not_ne_iff]
  exact (congrFun (read_disk s hx.le) i).trans hi

theorem every_open_cell (y : Realization R) :
    ∃ (k : ℕ) (s : FlagCell R k) (x : Fin k → ℝ), ‖x‖ < 1 ∧ disk s x = y := by
  have hne : (supp y).Nonempty := by
    obtain ⟨v,hv,_⟩ := exists_ne_zero_of_sum_ne_zero ((sum_supp y).trans_ne one_ne_zero)
    exact ⟨v,hv⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hne).ne'
  let s : FlagCell R k := ⟨(supp y).orderEmbOfFin hk, fun i j =>
    coeff_pair y ((mem_supp _ _).mp (orderEmbOfFin_mem _ _ i))
      ((mem_supp _ _).mp (orderEmbOfFin_mem _ _ j))⟩
  have he : univ.image s.val = supp y := image_orderEmbOfFin_univ _ _
  have hp : 0 < low (readFace s y) := by
    apply low_pos
    intro i
    exact (coeff_nonneg y _).lt_of_ne ((mem_supp _ _).mp (orderEmbOfFin_mem _ hk i)).symm
  have hsum : ∑ i, readFace s y i = 1 := by
    have h := sum_supp y
    rw [←he,sum_image s.val.injective.injOn] at h
    exact h
  have ht := norm_decode_lt hp
  refine ⟨k,s,decode (readFace s y),ht,?_⟩
  apply FlagSpace.ext
  intro f
  rw [disk_eval s ht.le, bary_decode (add_pos_of_pos_of_nonneg hp (norm_nonneg _)) hsum]
  have h := eval_supp y f
  rw [←he,sum_image s.val.injective.injOn] at h
  exact h

def param (s : FlagCell R n) : PartialEquiv (Fin n → ℝ) (Realization R) where
  toFun := disk s
  invFun := decode ∘ readFace s
  source := ball 0 1
  target := disk s '' ball 0 1
  map_source' := fun x hx => ⟨x,hx,rfl⟩
  map_target' := by
    rintro y ⟨x,hx,rfl⟩
    have he := (mem_ball_zero_iff.mp hx).le
    rw [comp_apply, read_disk s he, decode_bary he]
    exact hx
  left_inv' x hx := by
    have he := (mem_ball_zero_iff.mp hx).le
    rw [comp_apply,read_disk s he,decode_bary he]
  right_inv' := by
    rintro y ⟨x,hx,rfl⟩
    have he := (mem_ball_zero_iff.mp hx).le
    rw [comp_apply,read_disk s he,decode_bary he]

theorem param_continuous_symm (s : FlagCell R n) :
    ContinuousOn (param s).symm (param s).target := by
  have hr : Continuous (readFace s) := continuous_pi fun _ => coeff_continuous _
  apply decode_continuous.comp hr.continuousOn
  rintro _ ⟨x,hx,rfl⟩
  change 0 < scale (readFace s (disk s x))
  rw [read_disk s (mem_ball_zero_iff.mp hx).le]
  exact add_pos_of_pos_of_nonneg (low_pos (bary_pos (mem_ball_zero_iff.mp hx))) (norm_nonneg _)

theorem param_disjoint : (Set.univ : Set (Σ k, FlagCell R k)).PairwiseDisjoint
    (fun z => param z.2 '' ball 0 1) := by
  apply Set.pairwiseDisjoint_iff.mpr
  rintro ⟨n,s⟩ _ ⟨m,t⟩ _ ⟨y,⟨x,hx,rfl⟩,⟨z,hz,h⟩⟩
  have he : disk t z = disk s x := h
  apply face_injective
  exact (supp_disk s (mem_ball_zero_iff.mp hx)).symm.trans
    ((congrArg supp he.symm).trans (supp_disk t (mem_ball_zero_iff.mp hz)))

theorem param_frontier (s : FlagCell R n) :
    ∃ J : ∀ m, Finset (FlagCell R m), Set.MapsTo (param s) (sphere 0 1)
      (⋃ m < n, ⋃ t ∈ J m, param t '' closedBall 0 1) := by
  refine ⟨fun m => (faces_finite_dim (R := R) (face s) m).toFinset,?_⟩
  intro x hx
  obtain ⟨m,t,z,hz,he⟩ := every_open_cell (disk s x)
  have hs := supp_boundary s (mem_sphere_zero_iff_norm.mp hx)
  rw [←he,supp_disk t hz] at hs
  have hc := card_lt_card hs
  rw [card_face,card_face] at hc
  apply Set.mem_iUnion.mpr
  refine ⟨m, Set.mem_iUnion.mpr ⟨Nat.lt_of_succ_lt_succ hc,?_⟩⟩
  exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨(Set.Finite.mem_toFinset _).mpr hs.1,
    z,mem_closedBall_zero_iff.mpr hz.le,he⟩⟩

theorem param_weak (S : Set (Realization R)) (h : ∀ k (s : FlagCell R k),
    IsClosed (S ∩ param s '' closedBall 0 1)) : IsClosed S := by
  refine ⟨isOpen_iSup_iff.mpr (fun I => isOpen_iSup_iff.mpr (fun fI =>
    isOpen_iSup_iff.mpr (fun a => isOpen_coinduced.mpr ?_)))⟩
  let J := {z : Σ k, FlagCell R k | face z.2 ⊆ univ.image a}
  let E := ⋃ z ∈ J, S ∩ param z.2 '' closedBall 0 1
  have hc : IsClosed E := (faces_finite (univ.image a)).isClosed_biUnion fun z _ => h _ z.2
  have he : chart R a ⁻¹' S = chart R a ⁻¹' E := by
    ext w
    constructor
    · intro hw
      obtain ⟨k,s,x,hx,hs⟩ := every_open_cell (chart R a w)
      have hj : (⟨k,s⟩ : Σ m, FlagCell R m) ∈ J := by
        change face s ⊆ univ.image a
        rw [←supp_disk s hx,hs]
        exact supp_chart _
      exact Set.mem_iUnion.mpr ⟨⟨k,s⟩,Set.mem_iUnion.mpr ⟨hj,hw,
        x,mem_closedBall_zero_iff.mpr hx.le,hs⟩⟩
    · intro hw
      obtain ⟨_,hz⟩ := Set.mem_iUnion.mp hw
      obtain ⟨_,hs⟩ := Set.mem_iUnion.mp hz
      exact hs.1
  rw [Set.preimage_compl,he]
  exact (hc.preimage continuous_chart).isOpen_compl

/-- A regular CW model of the ordered flag realization, one open cell
per nonempty face. The disk charts commute with every order-preserving
relabelling of the face. -/
@[instance_reducible] def complex (R : V → V → Prop) : Topology.CWComplex (Set.univ : Set (Realization R)) where
  cell := FlagCell R
  map _ := param
  source_eq _ _ := rfl
  continuousOn _ := disk_continuous
  continuousOn_symm _ := param_continuous_symm
  pairwiseDisjoint' := param_disjoint
  mapsTo' _ := param_frontier
  closed' S _ := param_weak S
  union' := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨k,s,x,hx,he⟩ := every_open_cell y
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr
      ⟨s,x,mem_closedBall_zero_iff.mpr hx.le,he⟩⟩

/-- Naturality of the characteristic maps. It suffices that the relabelling
preserves the order within the given cell. -/
theorem transport_disk (s t : FlagCell R n) (p : V → V) (g : Realization R → Realization R)
    (hg : ∀ y f, (g y).eval f = y.eval (f ∘ p)) (hp : ∀ i, p (s.val i) = t.val i)
    (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) : g (disk s x) = disk t x := by
  apply FlagSpace.ext
  intro f
  rw [hg,disk_eval s (mem_closedBall_zero_iff.mp hx),disk_eval t (mem_closedBall_zero_iff.mp hx)]
  simp only [comp_apply,hp]

variable {U : Type} [Group U] (A : OrderAction U V)
    (hR : ∀ g x y, R (A.go g x) (A.go g y) ↔ R x y)

theorem move_disk (g : U) (s : FlagCell R n) (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) :
    move A hR g (disk s x) = disk (moveCell A hR g s) x :=
  transport_disk _ _ (A.go g) _ (fun _ _ => rfl) (fun _ => rfl) _ hx

theorem move_disk_iff (g : U) (s t : FlagCell R n) :
    (∀ x ∈ closedBall 0 1, move A hR g (disk s x) = disk t x) ↔
      ∀ i, A.go g (s.val i) = t.val i := by
  refine ⟨fun h => ?_,fun h => transport_disk _ _ (A.go g) _ (fun _ _ => rfl) h⟩
  have h0 : (0 : Fin n → ℝ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have he := (move_disk A hR g s 0 h0).symm.trans (h 0 h0)
  have hs := congrArg supp he
  have hlt : ‖(0 : Fin n → ℝ)‖ < 1 := by simp
  rw [supp_disk _ hlt,supp_disk _ hlt] at hs
  have hs' : Sigma.mk n (moveCell A hR g s) = Sigma.mk n t := face_injective hs
  have ht : moveCell A hR g s = t := eq_of_heq (Sigma.mk.inj_iff.mp hs').2
  exact fun i => congrArg (fun u : FlagCell R n => u.val i) ht

end FlagSpace

open Topology Metric

/-- Action by chart-preserving cellular homeomorphisms. In particular, a
cell preserved setwise must be fixed pointwise. -/
structure ChartAction (G : Type) [Group G] {Y : Type} [TopologicalSpace Y]
    (cw : CWComplex (Set.univ : Set Y)) where
  run : G → Y → Y
  unit : ∀ y, run 1 y = y
  mul : ∀ g h y, run (g*h) y = run g (run h y)
  cont : ∀ g, Continuous (run g)
  cellular : ∀ g n (s : cw.cell n), ∃ t : cw.cell n, ∀ x ∈ closedBall 0 1,
    run g (cw.map n s x) = cw.map n t x

namespace ChartAction
variable {G Y : Type} [Group G] [TopologicalSpace Y] {cw : CWComplex (Set.univ : Set Y)}
    (A : ChartAction G cw)

def finiteOrbits (n : ℕ) := Few (fun s t : cw.cell n =>
  ∃ g : G, ∀ x ∈ closedBall 0 1, A.run g (cw.map n s x) = cw.map n t x)

def fixCell {n : ℕ} (s : cw.cell n) : Subgroup G where
  carrier := {g | ∀ x ∈ closedBall 0 1, A.run g (cw.map n s x) = cw.map n s x}
  one_mem' _ _ := A.unit _
  mul_mem' {g h} hg hh x hx := by rw [A.mul,hh x hx,hg x hx]
  inv_mem' {g} hg x hx := by
    calc
      _ = A.run g⁻¹ (A.run g (cw.map n s x)) := congrArg _ (hg x hx).symm
      _ = _ := by rw [←A.mul,inv_mul_cancel,A.unit]

end ChartAction

/-- Generic geometric finiteness implication for cellular actions. This is
proved in ActionAssemble independently of the dyadic constructions. -/
def CWActionCriterion : Prop :=
  ∀ (G Y : Type) [Group G] [TopologicalSpace Y] [T2Space Y] [ContractibleSpace Y]
    (cw : CWComplex (Set.univ : Set Y)) (A : ChartAction G cw) (m : ℕ),
    (∀ n ≤ m, A.finiteOrbits n) →
    (∀ n ≤ m, ∀ s : cw.cell n, TypeF (A.fixCell s) (m-n)) → TypeF G m

namespace FlagSpace
variable {U V : Type} [Group U] [LinearOrder V] (A : OrderAction U V) {R : V → V → Prop}
    (hR : ∀ g x y, R (A.go g x) (A.go g y) ↔ R x y)

def cellularAction : ChartAction U (complex R) where
  run := move A hR
  unit := move_one A hR
  mul := move_mul A hR
  cont := move_continuous A hR
  cellular g _ s := ⟨moveCell A hR g s,move_disk A hR g s⟩

theorem fixCell_eq {n : ℕ} (s : FlagCell R n) :
    (cellularAction A hR).fixCell (n:=n) s = keep A (face s) := by
  apply SetLike.ext
  intro g
  change (∀ x ∈ closedBall 0 1, move A hR g (disk s x) = disk s x) ↔ _
  rw [move_disk_iff]
  constructor
  · intro h x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h i
  · exact fun h i => h _ (mem_image_of_mem _ (mem_univ i))

theorem orbits {n : ℕ} (h : Few (fun s t : FlagCell R n =>
    ∃ g : U, ∀ i, A.go g (s.val i) = t.val i)) :
    (cellularAction A hR).finiteOrbits n := by
  obtain ⟨k,c,hc⟩ := h
  refine ⟨k,c,fun s t hst => ?_⟩
  obtain ⟨g,hg⟩ := hc s t hst
  exact ⟨g,(move_disk_iff A hR g s t).mpr hg⟩

end FlagSpace

namespace Circle.LiftComplex
open DyadicAction FlagSpace

def liftAction : ChartAction T (complex near) := cellularAction lifts invariant

theorem liftAction_orbits (n : ℕ) : liftAction.finiteOrbits n :=
  orbits lifts invariant (few_cells n)

theorem liftAction_stabilizers (hb : BrownInput) {n : ℕ} (s : (complex near).cell n) :
    AllF (liftAction.fixCell s) := by
  unfold liftAction
  rw [fixCell_eq lifts (R := near) invariant (n:=n) s]
  have he : face (R := near) (n := n) s = vertices (n := n) s := by
    unfold face vertices
    congr 1
    exact Subsingleton.elim _ _
  rw [he]
  exact stabilizers_all (n:=n) hb s

/-- The periodic lift group requires no additional dyadic finiteness
assumption once the abstract CW action theorem and Brown's input hold. -/
theorem allF (criterion : CWActionCriterion) (hb : BrownInput) : AllF T := by
  let _ := contractible
  intro m
  exact criterion T _ _ liftAction m (fun n _ => liftAction_orbits n)
    (fun _ _ s => liftAction_stabilizers hb s _)

end Circle.LiftComplex

end
end Schesler
