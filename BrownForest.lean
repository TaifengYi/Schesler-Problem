/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import Solution
import all SolutionCore
import all Solution

@[expose] public section

open Relation Function

namespace Schesler.DyadicAction.Forest
noncomputable section

/-- The closed dyadic interval as an ordered set, with both endpoints. -/
abbrev I := Set.Icc (0 : D) 1
abbrev Leaf := I → D
abbrev Row := List Leaf

def lo (x : I) : I := ⟨x.val * powTwo (-1), by
  have h : (0:ℚ) ≤ (x.val:ℚ) := x.property.1
  have k : (x.val:ℚ) ≤ 1 := x.property.2
  change 0 ≤ (x.val:ℚ) * 2^(-1:ℤ) ∧ (x.val:ℚ) * 2^(-1:ℤ) ≤ 1
  norm_num
  constructor <;> linarith⟩

def hi (x : I) : I := ⟨rightAffine x.val, by
  have h : (0:ℚ) ≤ (x.val:ℚ) := x.property.1
  have k : (x.val:ℚ) ≤ 1 := x.property.2
  change 0 ≤ (rightAffine x.val:ℚ) ∧ (rightAffine x.val:ℚ) ≤ 1
  rw [rightAffine_apply]
  constructor <;> linarith⟩

theorem lo_val (x : I) : ((lo x).val:ℚ) = (x.val:ℚ)/2 := by
  change (x.val:ℚ) * 2^(-1:ℤ) = _
  rw [zpow_neg_one]
  exact (div_eq_mul_inv _ _).symm

theorem hi_val (x : I) : ((hi x).val:ℚ) = (1+(x.val:ℚ))/2 :=
  rightAffine_apply x.val

theorem halves (x : I) : (∃ y, lo y = x) ∨ (∃ y, hi y = x) := by
  have ha : (0:ℚ) ≤ (x.val:ℚ) := x.property.1
  have hb : (x.val:ℚ) ≤ 1 := x.property.2
  rcases le_total (x.val:ℚ) (1/2) with h|h
  · let y : I := ⟨x.val + x.val, by
      change 0 ≤ (x.val:ℚ) + x.val ∧ (x.val:ℚ) + x.val ≤ 1
      constructor <;> linarith⟩
    left
    refine ⟨y, Subtype.ext (Subtype.ext ?_)⟩
    rw [lo_val]
    change ((x.val:ℚ) + x.val)/2 = _
    ring
  · let y : I := ⟨rightAffine.symm x.val, by
      change (0:ℚ) ≤ (rightAffine.symm x.val:ℚ) ∧ (rightAffine.symm x.val:ℚ) ≤ 1
      rw [rightAffine_symm]
      constructor <;> linarith⟩
    right
    exact ⟨y, Subtype.ext (rightAffine.apply_symm_apply _)⟩

/-- One caret, inserted at any leaf. -/
inductive Split : Row → Row → Prop
  | first (c : Leaf) (r : Row) : Split (c :: r) ((c ∘ lo) :: (c ∘ hi) :: r)
  | next (c : Leaf) {r s : Row} : Split r s → Split (c :: r) (c :: s)

abbrev Expands := ReflTransGen Split

variable {r s t : Row}

theorem Split.length (h : Split r s) : s.length = r.length+1 := by
  induction h with
  | first => simp
  | next c h ih => simp [ih]

theorem length_le (h : Expands r s) : r.length ≤ s.length := by
  induction h with
  | refl => exact le_rfl
  | tail h e ih => rw [e.length]; omega

theorem eq_of_length (h : Expands r s) (hl : s.length ≤ r.length) : r = s := by
  rcases h.cases_tail with e|⟨q,u,v⟩
  · exact e.symm
  · have := length_le u
    rw [v.length] at hl
    omega

theorem split_diamond (a b c : Row) (h : Split a b) (k : Split a c) :
    ∃ d, ReflGen Split b d ∧ ReflTransGen Split c d := by
  induction h generalizing c with
  | first x r =>
    cases k with
    | first => exact ⟨_,.refl,.refl⟩
    | next _ e => exact ⟨_,.single (.next _ (.next _ e)),.single (.first _ _)⟩
  | next x e ih =>
    cases k with
    | first => exact ⟨_,.single (.first _ _),.single (.next _ (.next _ e))⟩
    | next _ f =>
      obtain ⟨q,hq,hq'⟩ := ih _ f
      refine ⟨x :: q,?_,ReflTransGen.lift (List.cons x) (fun _ _ => Split.next _) _ _ hq'⟩
      cases hq with
      | refl => exact .refl
      | single e => exact .single (.next _ e)

theorem confluent (a : Expands r s) (b : Expands r t) : Join Expands s t :=
  church_rosser split_diamond a b

theorem compatible_trans (h : Join Expands r s) (k : Join Expands s t) :
    Join Expands r t := by
  obtain ⟨a,ha,h'a⟩ := h
  obtain ⟨b,hb,h'b⟩ := k
  obtain ⟨u,hu,h'u⟩ := confluent h'a hb
  exact ⟨u,ha.trans hu,h'b.trans h'u⟩

def root (g : F) : Leaf := fun x => g.val x.val

theorem push_split (f : D → D) (h : Split r s) :
    Split (r.map (f ∘ ·)) (s.map (f ∘ ·)) := by
  induction h with
  | first => exact .first _ _
  | next x e ih => exact .next _ ih

theorem push (f : D → D) (h : Expands r s) :
    Expands (r.map (f ∘ ·)) (s.map (f ∘ ·)) :=
  ReflTransGen.lift (fun q : Row => q.map (f ∘ ·)) (fun _ _ => push_split f) _ _ h

theorem push_join (f : D → D) (h : Join Expands r s) :
    Join Expands (r.map (f ∘ ·)) (s.map (f ∘ ·)) := by
  obtain ⟨q,a,b⟩ := h
  exact ⟨_,push f a,push f b⟩

theorem cons_expand (x : Leaf) (h : Expands r s) : Expands (x :: r) (x :: s) :=
  ReflTransGen.lift (List.cons x) (fun _ _ => Split.next _) _ _ h

theorem rot_join {f : F} (hf : Rot f) : Join Expands [root 1] [root f] := by
  have a : root f ∘ lo ∘ lo = root 1 ∘ lo := by
    funext x
    apply Subtype.ext
    change (f.val (lo (lo x)).val:ℚ) = ((lo x).val:ℚ)
    rw [hf.1 _ (x.val:ℚ) x.property.1 x.property.2 (by rw [lo_val,lo_val]; ring),lo_val]
    ring
  have b : root f ∘ lo ∘ hi = root 1 ∘ hi ∘ lo := by
    funext x
    apply Subtype.ext
    change (f.val (lo (hi x)).val:ℚ) = ((hi (lo x)).val:ℚ)
    rw [hf.2.1 _ (x.val:ℚ) x.property.1 x.property.2 (by rw [lo_val,hi_val]; ring),
      hi_val,lo_val]
    ring
  have c : root f ∘ hi = root 1 ∘ hi ∘ hi := by
    funext x
    apply Subtype.ext
    change (f.val (hi x).val:ℚ) = ((hi (hi x)).val:ℚ)
    rw [hf.2.2 _ (x.val:ℚ) x.property.1 x.property.2 (by rw [hi_val]; ring),hi_val,hi_val]
    ring
  have l : Expands [root 1] [root 1 ∘ lo,root 1 ∘ hi ∘ lo,root 1 ∘ hi ∘ hi] :=
    .head (.first _ _) (.single (.next _ (.first _ _)))
  refine ⟨_,l,?_⟩
  rw [←a,←b,←c]
  exact .head (.first _ _) (.single (.first _ _))

theorem lift_join {f : F} (h : Join Expands [root 1] [root f]) :
    Join Expands [root 1] [root (liftRight f)] := by
  have a : root (liftRight f) ∘ lo = root 1 ∘ lo := by
    funext x
    apply lift_left
    rw [lo_val]
    have hx : (x.val:ℚ) ≤ 1 := x.property.2
    linarith
  have b : root (liftRight f) ∘ hi = rightAffine ∘ root f := by
    funext x
    change rightAffine (f.val (rightAffine.symm (rightAffine x.val))) = _
    rw [rightAffine.symm_apply_apply]
    rfl
  obtain ⟨u,hu,hv⟩ := push_join rightAffine h
  refine ⟨_,.head (.first _ _) (cons_expand _ hu),.head (.first _ _) ?_⟩
  rw [a,b]
  exact cons_expand _ hv

def compatible : Subgroup F where
  carrier := {g | Join Expands [root 1] [root g]}
  one_mem' := ⟨_,.refl,.refl⟩
  mul_mem' {g h} hg hh := compatible_trans hg (push_join g.val hh)
  inv_mem' {g} hg := by
    have h : Join Expands [root (g⁻¹ * g)] [root g⁻¹] := by
      obtain ⟨u,hu,hv⟩ := push_join (g⁻¹).val hg
      exact ⟨_,hv,hu⟩
    rw [inv_mul_cancel] at h
    exact h

/-- It suffices to check the two tree rotations. Confluence extends the
common-refinement calculation to every pair of elements of the PL group. -/
theorem root_join (g h : F) : Join Expands [root g] [root h] := by
  obtain ⟨f,hf⟩ := rotation
  have hs : RotSub f ≤ compatible := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases hx with e|e
    · rw [show x = f from e]
      exact rot_join hf
    · rw [show x = liftRight f from e]
      exact lift_join (rot_join hf)
  have he : Join Expands [root g] [root (g * (g⁻¹ * h))] :=
    push_join g.val (hs (generated_by_rotation hf (g⁻¹ * h)))
  rwa [mul_inv_cancel_left] at he

theorem Split.reflect_map (h : Split r s) {a b : D → D}
    (he : s.map (a ∘ ·) = s.map (b ∘ ·)) :
    r.map (a ∘ ·) = r.map (b ∘ ·) := by
  induction h with
  | first c r =>
    simp only [List.map_cons,List.cons.injEq] at he ⊢
    refine ⟨?_,he.2.2⟩
    funext x
    rcases halves x with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact congrFun he.1 y
    · exact congrFun he.2.1 y
  | next c e ih =>
    simp only [List.map_cons,List.cons.injEq] at he ⊢
    exact ⟨he.1,ih he.2⟩

theorem reflect_map (h : Expands r s) {a b : D → D}
    (he : s.map (a ∘ ·) = s.map (b ∘ ·)) :
    r.map (a ∘ ·) = r.map (b ∘ ·) := by
  induction h with
  | refl => exact he
  | tail _ e ih => exact ih (e.reflect_map he)

theorem split_finite (r : Row) : {s | Split r s}.Finite := by
  induction r with
  | nil =>
    apply Set.finite_empty.subset
    intro s hs
    cases hs
  | cons x r ih =>
    refine ((ih.image (List.cons x)).insert ((x ∘ lo) :: (x ∘ hi) :: r)).subset ?_
    intro s hs
    cases hs with
    | first => exact .inl rfl
    | next _ e => exact .inr ⟨_,e,rfl⟩

theorem expands_finite (r : Row) (N : ℕ) :
    {s | Expands r s ∧ s.length ≤ N}.Finite := by
  induction N with
  | zero =>
    apply (Set.finite_singleton r).subset
    rintro s ⟨h,hs⟩
    exact (eq_of_length h (hs.trans (Nat.zero_le _))).symm
  | succ N ih =>
    refine ((ih.biUnion (fun t _ => split_finite t)).insert r).subset ?_
    rintro s ⟨h,hs⟩
    rcases h.cases_tail with e|⟨t,ht,e⟩
    · exact .inl e
    · rw [e.length] at hs
      exact .inr (Set.mem_iUnion₂.mpr ⟨t,⟨ht,by omega⟩,e⟩)

/-- The elementary forests above a parametrized interval, including
the unsplit intervals. Charts retain their full parametrization. -/
structure Vertex where
  leaves : Row
  valid : ∃ g : F, Expands [root g] leaves

theorem leaves_injective : Injective Vertex.leaves := by
  rintro ⟨_,_⟩ ⟨_,_⟩ e
  cases e
  rfl

instance : PartialOrder Vertex where
  le x y := Expands x.leaves y.leaves
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm _ _ h k := leaves_injective (eq_of_length h (length_le k))

def topLeaf (g : F) : Vertex := ⟨[root g],g,.refl⟩

instance : Inhabited Vertex := ⟨topLeaf 1⟩

def height (x : Vertex) := x.leaves.length

theorem height_pos (x : Vertex) : 0 < height x := by
  obtain ⟨_,h⟩ := x.valid
  exact length_le h

theorem height_strict : StrictMono height := by
  intro x y h
  exact lt_of_not_ge (fun e => h.ne (leaves_injective (eq_of_length h.le e)))

instance : MulAction F Vertex where
  smul g x := ⟨x.leaves.map (g.val ∘ ·),by
    obtain ⟨k,hk⟩ := x.valid
    exact ⟨g*k,push g.val hk⟩⟩
  one_smul x := leaves_injective (List.map_id (l := x.leaves))
  mul_smul g h x := leaves_injective (List.map_map (l := x.leaves) (g := (g.val ∘ ·)) (f := (h.val ∘ ·))).symm

theorem smul_topLeaf (g k : F) : g • topLeaf k = topLeaf (g*k) := rfl

theorem height_smul (g : F) (x : Vertex) : height (g • x) = height x :=
  List.length_map _

theorem smul_le (g : F) {x y : Vertex} (h : x ≤ y) : g • x ≤ g • y := push g.val h

theorem free (g : F) (x : Vertex) (h : g • x = x) : g = 1 := by
  obtain ⟨k,hk⟩ := x.valid
  have he : x.leaves.map (g.val ∘ ·) = x.leaves.map ((1:F).val ∘ ·) :=
    congrArg Vertex.leaves (h.trans (one_smul F x).symm)
  have he' : [root (g*k)] = [root k] := reflect_map hk he
  have h' : root (g*k) = root k := (List.cons.inj he').1
  suffices g*k = k from mul_right_cancel (this.trans (one_mul k).symm)
  apply Subtype.ext
  apply OrderIso.ext
  funext y
  by_cases hy : y ≤ 0 ∨ 1 ≤ y
  · exact ((g*k).property.2 _ hy).trans (k.property.2 _ hy).symm
  push Not at hy
  exact congrFun h' ⟨y,hy.1.le,hy.2.le⟩

theorem directed (x y : Vertex) : ∃ z, x ≤ z ∧ y ≤ z := by
  obtain ⟨g,hg⟩ := x.valid
  obtain ⟨k,hk⟩ := y.valid
  have a : Join Expands x.leaves [root g] := ⟨_,.refl,hg⟩
  have b : Join Expands [root k] y.leaves := ⟨_,hk,.refl⟩
  obtain ⟨u,hx,hy⟩ := compatible_trans (compatible_trans a (root_join g k)) b
  exact ⟨⟨u,g,hg.trans hx⟩, hx,hy⟩

instance : IsDirectedOrder Vertex := ⟨directed⟩

def chamber (N : ℕ) : Set Vertex := {x | topLeaf 1 ≤ x ∧ height x ≤ N}

theorem chamber_finite (N : ℕ) : (chamber N).Finite :=
  (expands_finite [root 1] N).preimage leaves_injective.injOn

theorem move_to_base (x : Vertex) : ∃ g : F, topLeaf 1 ≤ g • x := by
  obtain ⟨g,hg⟩ := x.valid
  have h : g⁻¹ • topLeaf g ≤ g⁻¹ • x := smul_le _ hg
  rw [smul_topLeaf,inv_mul_cancel] at h
  exact ⟨_,h⟩

section Powers

variable {d n : ℕ}
abbrev Power (d : ℕ) := Fin d → Vertex

theorem power_directed (x y : Power d) : ∃ z, x ≤ z ∧ y ≤ z := by
  choose z hz using fun i => directed (x i) (y i)
  exact ⟨z,fun i => (hz i).1,fun i => (hz i).2⟩

theorem power_free (g : Fin d → F) (x : Power d) (h : g • x = x) : g = 1 :=
  funext fun i => free (g i) (x i) (congrFun h i)

theorem power_mono (g : Fin d → F) {x y : Power d} (h : x ≤ y) : g • x ≤ g • y :=
  fun i => smul_le _ (h i)

/-- Every weak simplex (degeneracies included) in the bounded filtration
can be moved into one finite chamber uniformly in the length of the chain. -/
theorem bounded_chains (d N : ℕ) :
    ∃ S : Set (Power d), S.Finite ∧ ∀ n (x : Fin (n+1) → Power d), Monotone x →
      (∀ j i, height (x j i) ≤ N) → ∃ g : Fin d → F, ∀ j, g • x j ∈ S := by
  refine ⟨{x | ∀ i, x i ∈ chamber N}, Set.Finite.pi' (fun _ => chamber_finite N),?_⟩
  intro n x hx hN
  choose g hg using fun i => move_to_base (x 0 i)
  refine ⟨g,fun j i => ⟨(hg i).trans (smul_le _ (hx (Fin.zero_le j) i)),?_⟩⟩
  change height (g i • x j i) ≤ N
  rw [height_smul]
  exact hN j i

abbrev Chain (d N n : ℕ) :=
  {x : Fin (n+1) → Power d // Monotone x ∧ ∀ j i, height (x j i) ≤ N}

theorem chain_orbits (d N n : ℕ) :
    Few (fun x y : Chain d N n => ∃ g : Fin d → F, ∀ i, g • x.val i = y.val i) := by
  classical
  obtain ⟨S,hS,h⟩ := bounded_chains d N
  let : Finite S := Set.finite_coe_iff.mpr hS
  choose g hg using fun x : Chain d N n => h n x.val x.property.1 x.property.2
  let c (x : Chain d N n) (j : Fin (n+1)) : S := ⟨g x • x.val j,hg x j⟩
  apply few_of_code c
  intro x y he
  refine ⟨(g y)⁻¹ * g x, fun j => ?_⟩
  have e : g x • x.val j = g y • y.val j := congrArg Subtype.val (congrFun he j)
  rw [mul_smul,e,inv_smul_smul]

end Powers

/-- Endpoints and affine coordinates for a dyadic leaf. -/
def AffineLeaf (c : Leaf) (a b : ℚ) : Prop :=
  Aligned a b ∧ ∀ x : I, (c x:ℚ) = a + (b-a)*(x.val:ℚ)

inductive Sheet : Row → ℚ → ℚ → Prop
  | empty (a : ℚ) : Sheet [] a a
  | step {x : Leaf} {r : Row} {a b c : ℚ} :
      AffineLeaf x a b → Sheet r b c → Sheet (x :: r) a c

theorem affine_halves {x : Leaf} {a b : ℚ} (h : AffineLeaf x a b) :
    AffineLeaf (x ∘ lo) a ((a+b)/2) ∧ AffineLeaf (x ∘ hi) ((a+b)/2) b := by
  obtain ⟨⟨k,m,rfl,rfl⟩,h⟩ := h
  constructor
  · refine ⟨⟨2*k,m+1,?_,?_⟩,fun t => ?_⟩
    · push_cast; rw [pow_succ]; ring
    · push_cast; rw [pow_succ]; ring
    · rw [Function.comp_apply,h,lo_val]
      ring
  · refine ⟨⟨2*k+1,m+1,?_,?_⟩,fun t => ?_⟩
    · push_cast; rw [pow_succ]; ring
    · push_cast; rw [pow_succ]; ring
    · rw [Function.comp_apply,h,hi_val]
      ring

theorem Split.sheet {a b : ℚ} (h : Split r s) (hr : Sheet r a b) : Sheet s a b := by
  induction h generalizing a with
  | first =>
    cases hr with
    | step x y => exact .step (affine_halves x).1 (.step (affine_halves x).2 y)
  | next _ _ ih =>
    cases hr with
    | step x y => exact .step x (ih y)

theorem base_sheet (h : Expands [root 1] r) : Sheet r 0 1 := by
  induction h with
  | refl =>
    refine .step (b:=1) ⟨⟨0,0,by norm_num,by norm_num⟩,?_⟩ (.empty 1)
    intro x
    change (x.val:ℚ) = _
    ring
  | tail _ e ih => exact e.sheet ih

theorem Sheet.enumerate {a b : ℚ} (h : Sheet r a b) :
    ∃ y : ℕ → ℚ, y 0 = a ∧ y r.length = b ∧
    ∀ (i : ℕ) (hi : i < r.length), AffineLeaf r[i] (y i) (y (i+1)) := by
  induction h with
  | empty a => exact ⟨fun _ => a,rfl,rfl,by simp⟩
  | @step x r a b c h _ ih =>
    obtain ⟨y,hy,hy',e⟩ := ih
    let z : ℕ → ℚ := fun i => Nat.casesOn i a y
    refine ⟨z,rfl,hy',?_⟩
    rintro (_|i) hi
    · change AffineLeaf x a (y 0)
      rw [hy]
      exact h
    · exact e i (by simpa using hi)

private theorem standardize (x : Vertex) :
    ∃ g : F, ∀ (i : ℕ) (h : i < height x) (t : I),
      (g.val (x.leaves[i] t) : ℚ) =
        comb (height x) i + (comb (height x) (i+1) - comb (height x) i)*(t.val:ℚ) := by
  obtain ⟨k,hk⟩ := x.valid
  have hh : Expands [root 1] (k⁻¹ • x).leaves := by
    have h : k⁻¹ • topLeaf k ≤ k⁻¹ • x := smul_le _ hk
    rw [smul_topLeaf,inv_mul_cancel] at h
    exact h
  obtain ⟨y,hy,hy',e⟩ := (base_sheet hh).enumerate
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (height_pos x).ne'
  have he : (k⁻¹ • x).leaves.length = n+1 := (height_smul _ _).trans hn
  have hm : Mesh (n+1) y :=
    ⟨hy,by rwa [← he], fun i hi => (e i (by omega)).1⟩
  obtain ⟨f,hf⟩ := rotation
  obtain ⟨u,_,hu⟩ := normalize hf n y hm
  refine ⟨u*k⁻¹,fun i hi t => ?_⟩
  have hi' : i < n+1 := by omega
  have h := (e i (by omega)).2 t
  change (((x.leaves.map ((k⁻¹).val ∘ ·))[i]'(by rw [List.length_map]; exact hi)) t:ℚ) = _ at h
  rw [List.getElem_map] at h
  have h' := hu i hi' _ (t.val:ℚ) t.property.1 t.property.2 h
  change height x = n+1 at hn
  rw [← hn] at h'
  exact h'

/-- Height is a complete invariant of a vertex orbit, including the
individual parametrizations as well as the interval endpoints. -/
theorem transitive_height {x y : Vertex} (h : height x = height y) :
    ∃ g : F, g • x = y := by
  obtain ⟨a,ha⟩ := standardize x
  obtain ⟨b,hb⟩ := standardize y
  have e : a • x = b • y := by
    apply leaves_injective
    change x.leaves.map (a.val ∘ ·) = y.leaves.map (b.val ∘ ·)
    refine List.ext_getElem (by rw [List.length_map,List.length_map]; exact h) ?_
    intro i hi hj
    rw [List.getElem_map,List.getElem_map]
    funext t
    apply Subtype.ext
    have h1 := ha i (by rw [List.length_map] at hi; exact hi) t
    have h2 := hb i (by rw [List.length_map] at hj; exact hj) t
    rw [h] at h1
    exact h1.trans h2.symm
  exact ⟨b⁻¹*a,by rw [mul_smul,e,inv_smul_smul]⟩

/-! ### Cubical cells and their discrete Morse matching

Read a word from left to right. A false entry denotes one unchanged
interval, a true entry one binary split. The top vertex sees respectively
one and two leaves. This code remembers the order of the independent
splits, as required for the action of the interval group. -/

abbrev Word := List Bool

def width : Word → ℕ
  | [] => 0
  | false :: w => width w + 1
  | true :: w => width w + 2

def dim : Word → ℕ
  | [] => 0
  | false :: w => dim w
  | true :: w => dim w + 1

theorem width_eq (w : Word) : width w = w.length + dim w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [dim,width,List.length_cons,ih] <;> omega

/-- The upper facets split one caret into two unmarked intervals. -/
inductive Upper : Word → Word → Prop
  | front (w : Word) : Upper (true :: w) (false :: false :: w)
  | later (b : Bool) {u v : Word} : Upper u v → Upper (b :: u) (b :: v)

/-- The lower facets leave the selected interval unsplit. -/
inductive Lower : Word → Word → Prop
  | front (w : Word) : Lower (true :: w) (false :: w)
  | later (b : Bool) {u v : Word} : Lower u v → Lower (b :: u) (b :: v)

variable {u v w : Word}

theorem Upper.size (e : Upper u v) : width v = width u ∧ dim u = dim v + 1 := by
  induction e with
  | front => simp [width,dim]
  | later b e ih => cases b <;> simp [width,dim,ih.1,ih.2]

theorem Lower.size (e : Lower u v) : width v + 1 = width u ∧ dim u = dim v + 1 := by
  induction e with
  | front => simp [width,dim]
  | later b e ih => cases b <;> simp only [width,dim] <;> omega

/-- Skip initial singleton-caret blocks. Interchange a leading caret
with two singletons at the first position where this is possible. -/
def mate : Word → Word
  | [] => []
  | [false] => [false]
  | true :: w => false :: false :: w
  | false :: false :: w => true :: w
  | false :: true :: w => false :: true :: mate w

theorem mate_involutive (w : Word) : mate (mate w) = w := by
  induction w using mate.induct <;> simp [mate, *]

theorem mate_width (w : Word) : width (mate w) = width w := by
  induction w using mate.induct <;> simp [mate,width, *]

theorem mate_cases (w : Word) :
    mate w = w ∨ Upper w (mate w) ∨ Upper (mate w) w := by
  induction w using mate.induct with
  | case1 => exact .inl rfl
  | case2 => exact .inl rfl
  | case3 => exact .inr (.inl (.front _))
  | case4 => exact .inr (.inr (.front _))
  | case5 w ih =>
    rw [mate]
    rcases ih with h|h|h
    · exact .inl (by rw [h])
    · exact .inr (.inl (.later _ (.later _ h)))
    · exact .inr (.inr (.later _ (.later _ h)))

/-- Strict potential at fixed top height. The extra unit for a skipped
block pays for the change of pivot when an earlier caret is split. -/
def cost : Word → ℕ
  | [] => 0
  | [false] => 0
  | true :: w => 2 * dim w + 2
  | false :: false :: w => 2 * dim w + 3
  | false :: true :: w => cost w + 4

theorem cost_bound (w : Word) : 2 * dim w ≤ cost w := by
  induction w using mate.induct <;> simp only [cost,dim] <;> omega

theorem upper_cost (e : Upper u v) : v = mate u ∨ cost v < cost u := by
  induction u using mate.induct generalizing v with
  | case1 => cases e
  | case2 =>
    cases e with
    | later _ e => cases e
  | case3 w =>
    cases e with
    | front => exact .inl rfl
    | later _ h =>
      right
      have := h.size.2
      simp only [cost]
      omega
  | case4 w =>
    cases e with
    | later _ e =>
      cases e with
      | later _ h =>
        right
        have := h.size.2
        simp only [cost]
        omega
  | case5 w ih =>
    cases e with
    | later _ e =>
      cases e with
      | front =>
        right
        have := cost_bound w
        simp only [cost,dim]
        omega
      | later _ h =>
        rcases ih h with e'|e'
        · left; rw [e',mate]
        · right; simp only [cost]; omega

theorem paired_cost (h : Upper u (mate u)) : cost u < cost (mate u) := by
  induction u using mate.induct with
  | case1 => cases h
  | case2 => have := h.size.2; simp [mate] at this
  | case3 => simp [mate,cost]
  | case4 => have := h.size.2; simp [mate,dim] at this; omega
  | case5 w ih =>
    rw [mate] at h ⊢
    cases h with
    | later _ h =>
      cases h with
      | later _ h => simp only [cost]; exact Nat.add_lt_add_right (ih h) _

def critical : ℕ → Bool → Word
  | 0, false => []
  | 0, true => [false]
  | n+1, b => false :: true :: critical n b

theorem critical_data (n : ℕ) (b : Bool) :
    mate (critical n b) = critical n b ∧ dim (critical n b) = n ∧
    width (critical n b) = 3*n + b.toNat := by
  induction n with
  | zero => cases b <;> exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [critical,mate,dim,width,ih.1,ih.2.1,ih.2.2]
    simp only [true_and]; omega

theorem critical_iff (w : Word) : mate w = w ↔ ∃ b, w = critical (dim w) b := by
  constructor
  · induction w using mate.induct with
    | case1 => exact fun _ => ⟨false,rfl⟩
    | case2 => exact fun _ => ⟨true,rfl⟩
    | case3 => simp [mate]
    | case4 => simp [mate]
    | case5 w ih =>
      intro h
      simp only [mate,List.cons.injEq,true_and] at h
      obtain ⟨b,hb⟩ := ih h
      exact ⟨b,congrArg (fun l => false :: true :: l) hb⟩
  · rintro ⟨b,h⟩
    exact h.symm ▸ (critical_data (dim w) b).1

/-- Simultaneous expansion, consuming one input leaf per letter. -/
def lay : Word → Row → Row
  | [],_ => []
  | _::_,[] => []
  | false::w,x::r => x :: lay w r
  | true::w,x::r => (x ∘ lo) :: (x ∘ hi) :: lay w r

theorem lay_length (h : w.length = r.length) : (lay w r).length = width w := by
  induction w generalizing r with
  | nil => rfl
  | cons b w ih =>
    cases r with
    | nil => simp at h
    | cons x r =>
      have hh : w.length = r.length := by simpa using h
      cases b <;> simp [lay,width,ih hh]

theorem lay_map (w : Word) (r : Row) (a : D → D) :
    lay w (r.map (a ∘ ·)) = (lay w r).map (a ∘ ·) := by
  induction w generalizing r with
  | nil => rfl
  | cons b w ih =>
    cases r with
    | nil => rfl
    | cons x r =>
      cases b <;> simp only [List.map_cons,lay,ih] ; rfl

theorem lay_injective (h : w.length = r.length) (k : w.length = s.length)
    (e : lay w r = lay w s) : r = s := by
  induction w generalizing r s with
  | nil =>
    simp only [List.length_nil,eq_comm (a:=0),List.length_eq_zero_iff] at h k
    exact h.trans k.symm
  | cons b w ih =>
    cases r with
    | nil => simp at h
    | cons x r =>
      cases s with
      | nil => simp at k
      | cons y s =>
        simp only [List.length_cons,Nat.succ.injEq] at h k
        cases b with
        | false =>
          simp only [lay,List.cons.injEq] at e
          exact congrArg₂ List.cons e.1 (ih h k e.2)
        | true =>
          simp only [lay,List.cons.injEq] at e
          refine congrArg₂ List.cons ?_ (ih h k e.2.2)
          funext t
          rcases halves t with ⟨z,rfl⟩|⟨z,rfl⟩
          · exact congrFun e.1 z
          · exact congrFun e.2.1 z

theorem lay_expands (h : w.length = r.length) : Expands r (lay w r) := by
  induction w generalizing r with
  | nil =>
    obtain rfl : r = [] := List.length_eq_zero_iff.mp h.symm
    exact .refl
  | cons b w ih =>
    cases r with
    | nil => simp at h
    | cons x r =>
      have e := ih (r:=r) (by simpa using h)
      cases b with
      | false => exact cons_expand _ e
      | true => exact .head (.first _ _) (cons_expand _ (cons_expand _ e))

theorem has_height (n : ℕ) (hn : 0 < n) : ∃ x : Vertex, height x = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; exact ⟨topLeaf 1,rfl⟩
    obtain ⟨x,hx⟩ := ih (by omega)
    obtain ⟨k,hk⟩ := x.valid
    obtain ⟨c,r,e⟩ := List.exists_cons_of_ne_nil (show x.leaves ≠ [] by
      intro e; simp [height,e] at hx; omega)
    rw [e] at hk
    refine ⟨⟨_,k,hk.tail (.first _ _)⟩,?_⟩
    change (_ :: _ :: r).length = n+1
    simp [height,e] at hx
    simp [hx]

def expandAt (w : Word) (x : Vertex) (h : w.length = height x) : Vertex :=
  ⟨lay w x.leaves,by
    obtain ⟨g,hg⟩ := x.valid
    exact ⟨g,hg.trans (lay_expands h)⟩⟩

theorem expandAt_height (w : Word) (x : Vertex) (h : w.length = height x) :
    height (expandAt w x h) = width w := lay_length h

theorem expandAt_smul (w : Word) (x : Vertex) (h : w.length = height x) (g : F) :
    expandAt w (g • x) (by rw [height_smul];exact h) = g • expandAt w x h :=
  leaves_injective (lay_map w x.leaves g.val)

/-- Every matching of adjacent leaves admits a unique simultaneous
contraction. Existence uses height transitivity, uniqueness uses the
full coordinate maps on both halves of every affected leaf. -/
theorem contract_unique (w : Word) (x : Vertex) (h : width w = height x) :
    ∃! y : Vertex, ∃ p : w.length = height y, expandAt w y p = x := by
  have hw : 0 < w.length := by
    cases w with
    | nil => have := height_pos x; rw [← h] at this; exact this
    | cons => simp
  obtain ⟨z,hz⟩ := has_height _ hw
  obtain ⟨g,hg⟩ := transitive_height ((expandAt_height w z hz.symm).trans h)
  have p : w.length = height (g • z) := (height_smul _ _).trans hz |>.symm
  have hp : expandAt w (g • z) p = x := (expandAt_smul w z hz.symm g).trans hg
  refine ⟨_,⟨p,hp⟩,?_⟩
  rintro y ⟨q,hq⟩
  exact leaves_injective (lay_injective q p (congrArg Vertex.leaves (hq.trans hp.symm)))

structure Cell where
  vertex : Vertex
  word : Word
  size : width word = height vertex

def Cell.bottom (x : Cell) : Vertex :=
  Classical.choose (ExistsUnique.exists (contract_unique x.word x.vertex x.size))

theorem Cell.bottom_spec (x : Cell) :
    ∃ p : x.word.length = height x.bottom, expandAt x.word x.bottom p = x.vertex :=
  Classical.choose_spec (ExistsUnique.exists (contract_unique x.word x.vertex x.size))

theorem Cell.bottom_le (x : Cell) : x.bottom ≤ x.vertex := by
  obtain ⟨p,hp⟩ := x.bottom_spec
  rw [←hp]
  exact lay_expands p

theorem Cell.ext {x y : Cell} (h : x.vertex = y.vertex) (e : x.word = y.word) : x = y := by
  cases x
  cases y
  cases h
  cases e
  rfl

instance : MulAction F Cell where
  smul g x := ⟨g • x.vertex,x.word,by rw [height_smul,x.size]⟩
  one_smul _ := Cell.ext (one_smul _ _) rfl
  mul_smul _ _ _ := Cell.ext (mul_smul _ _ _) rfl

theorem Cell.free (g : F) (x : Cell) (h : g • x = x) : g = 1 :=
  Forest.free g x.vertex (congrArg Cell.vertex h)

theorem Cell.bottom_smul (g : F) (x : Cell) : (g • x).bottom = g • x.bottom := by
  obtain ⟨p,hp⟩ := x.bottom_spec
  obtain ⟨q,hq⟩ := (g • x).bottom_spec
  have h : expandAt x.word (g • x.bottom) (by rw [height_smul];exact p) = g • x.vertex :=
    (expandAt_smul _ _ p g).trans (congrArg (g • ·) hp)
  exact (contract_unique _ _ (g • x).size).unique ⟨q,hq⟩ ⟨_,h⟩

theorem Cell.transitive_word {x y : Cell} (h : x.word = y.word) :
    ∃ g : F, g • x = y := by
  obtain ⟨g,hg⟩ := transitive_height (x.size.symm.trans ((congrArg width h).trans y.size))
  exact ⟨g,Cell.ext hg h⟩

theorem Lower.lay_split (e : Lower u v) (h : u.length = r.length) :
    Split (lay v r) (lay u r) := by
  induction e generalizing r with
  | front =>
    cases r with
    | nil => simp at h
    | cons => exact .first _ _
  | later b e ih =>
    cases r with
    | nil => simp at h
    | cons x r =>
      have h' := ih (r:=r) (by simpa using h)
      cases b
      · exact .next _ h'
      · exact .next _ (.next _ h')

theorem Upper.lay_split (e : Upper u v) (h : u.length = r.length) :
    ∃ s, Split r s ∧ lay u r = lay v s := by
  induction e generalizing r with
  | front =>
    cases r with
    | nil => simp at h
    | cons => exact ⟨_,.first _ _,rfl⟩
  | later b e ih =>
    cases r with
    | nil => simp at h
    | cons x r =>
      obtain ⟨s,hs,k⟩ := ih (r:=r) (by simpa using h)
      exact ⟨_,.next x hs,by cases b <;> simp [lay,k]⟩

namespace Cell

/-- A facet either keeps the top and resolves a caret into its two
children, or keeps the bottom and omits the caret. -/
def Facet (x y : Cell) : Prop :=
  (Upper x.word y.word ∧ x.vertex = y.vertex) ∨
    (Lower x.word y.word ∧ x.bottom = y.bottom)

theorem lay_bottom (x : Cell) : lay x.word x.bottom.leaves = x.vertex.leaves := by
  obtain ⟨_,h⟩ := x.bottom_spec
  exact congrArg Vertex.leaves h

theorem facet_edge {x y : Cell} (e : Facet x y) :
    (Split x.bottom.leaves y.bottom.leaves ∧ x.vertex = y.vertex) ∨
    (x.bottom = y.bottom ∧ Split y.vertex.leaves x.vertex.leaves) := by
  obtain ⟨p,_⟩ := x.bottom_spec
  obtain ⟨q,_⟩ := y.bottom_spec
  rcases e with ⟨h,k⟩|⟨h,k⟩
  · obtain ⟨z,hz,he⟩ := h.lay_split (r:=x.bottom.leaves) p
    rw [lay_bottom,k,← lay_bottom] at he
    have he' : y.word.length = z.length := by
      have := h.size
      have := width_eq x.word
      have := width_eq y.word
      rw [hz.length,← show x.word.length = x.bottom.leaves.length from p]
      omega
    have hy : y.bottom.leaves = z := lay_injective q he' he
    exact .inl ⟨by rw [hy];exact hz,k⟩
  · have hs := h.lay_split (r:=x.bottom.leaves) p
    rw [lay_bottom,k,lay_bottom] at hs
    exact .inr ⟨k,hs⟩

theorem facet_dim {x y : Cell} (e : Facet x y) : dim x.word = dim y.word+1 :=
  e.elim (fun h => h.1.size.2) (fun h => h.1.size.2)

theorem facet_smul (g : F) {x y : Cell} (e : Facet x y) : Facet (g • x) (g • y) := by
  rcases e with ⟨h,k⟩|⟨h,k⟩
  · exact .inl ⟨h,congrArg (g • ·) k⟩
  · exact .inr ⟨h,by rw [bottom_smul,bottom_smul,k]⟩

def partner (x : Cell) : Cell := ⟨x.vertex,mate x.word,(mate_width _).trans x.size⟩

theorem partner_involutive (x : Cell) : partner (partner x) = x :=
  Cell.ext rfl (mate_involutive x.word)

theorem partner_smul (g : F) (x : Cell) : partner (g • x) = g • partner x := rfl

theorem partner_cases (x : Cell) :
    partner x = x ∨ Facet x (partner x) ∨ Facet (partner x) x := by
  rcases mate_cases x.word with h|h|h
  · exact .inl (Cell.ext rfl h)
  · exact .inr (.inl (.inl ⟨h,rfl⟩))
  · exact .inr (.inr (.inl ⟨h,rfl⟩))

abbrev Decrease := Prod.Lex (α:=ℕ) (β:=ℕ) (· < ·) (· < ·)
def rank (x : Cell) := (width x.word,cost x.word)

theorem decrease_unpaired {x y : Cell} (h : Facet x y) (he : partner x ≠ y) :
    Decrease (rank y) (rank x) := by
  rcases h with ⟨e,k⟩|⟨e,_⟩
  · rcases upper_cost e with a|a
    · exact (he (Cell.ext k a.symm)).elim
    · unfold rank
      rw [e.size.1]
      exact .right _ a
  · exact .left _ _ (Nat.lt_of_succ_le e.size.1.le)

theorem decrease_paired {x y : Cell} (h : Facet x y) (he : partner x = y) :
    Decrease (rank x) (rank y) := by
  subst y
  rcases h with ⟨e,k⟩|⟨e,_⟩
  · change Decrease _ (width (mate x.word), cost (mate x.word))
    rw [mate_width]
    exact .right _ (paired_cost e)
  · have hh : width (mate x.word)+1 = width x.word := e.size.1
    rw [mate_width] at hh
    omega

theorem critical_orbits (n : ℕ) :
    ∃ code : {x : Cell // partner x = x ∧ dim x.word = n} → Bool,
      ∀ x y, code x = code y → ∃ g : F, g • x.val = y.val := by
  have h (x : {x : Cell // partner x = x ∧ dim x.word = n}) :
      ∃ b, x.val.word = critical n b := by
    obtain ⟨b,hb⟩ := (critical_iff x.val.word).mp (congrArg Cell.word x.property.1)
    exact ⟨b,hb.trans (congrArg (fun i => critical i b) x.property.2)⟩
  choose c hc using h
  exact ⟨c,fun x y e => transitive_word (by rw [hc x,hc y,e])⟩

end Cell

namespace Product

/-- The matching in finite products uses the first factor which has
a partner. Before that factor all cells are critical. -/
abbrev Cube (d : ℕ) := Fin d → Cell

open Cell

variable {d : ℕ} {x y : Cube d}

def Before (x : Cube d) (i : Fin d) : Prop := ∀ j, j < i → partner (x j) = x j
def Active (x : Cube d) (i : Fin d) : Prop := Before x i ∧ partner (x i) ≠ x i

theorem active_unique {i j : Fin d} (h : Active x i) (k : Active x j) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · exact (h.2 (k.1 i e)).elim
  · exact e
  · exact (k.2 (h.1 j e)).elim

theorem active_exists {i : Fin d} (h : partner (x i) ≠ x i) : ∃ j, Active x j := by
  obtain ⟨j,hj,hj'⟩ := wellFounded_lt.has_min
    {k : Fin d | partner (x k) ≠ x k} ⟨i,h⟩
  exact ⟨j,fun k hk => by_contra (fun e => hj' k e hk),hj⟩

open Classical in
def pair (x : Cube d) (i : Fin d) := if Active x i then partner (x i) else x i

theorem pair_active {i : Fin d} (h : Active x i) : pair x i = partner (x i) := by
  simp [pair,h]

theorem pair_inactive {i : Fin d} (h : ¬ Active x i) : pair x i = x i := by
  simp [pair,h]

theorem pair_critical (x : Cube d) (i : Fin d) :
    partner (pair x i) = pair x i ↔ partner (x i) = x i := by
  by_cases h : Active x i
  · rw [pair_active h,partner_involutive,eq_comm]
  · rw [pair_inactive h]

theorem pair_pivot (x : Cube d) (i : Fin d) : Active (pair x) i ↔ Active x i := by
  simp only [Active,Before,Ne,pair_critical]

theorem pair_involutive (x : Cube d) : pair (pair x) = x := by
  funext i
  by_cases h : Active x i
  · rw [pair_active ((pair_pivot _ _).mpr h),pair_active h,partner_involutive]
  · rw [pair_inactive (mt (pair_pivot _ _).mp h),pair_inactive h]

theorem pair_fixed (x : Cube d) : pair x = x ↔ ∀ i, partner (x i) = x i := by
  constructor
  · intro h i
    by_contra e
    obtain ⟨j,hj⟩ := active_exists e
    exact hj.2 ((pair_active hj).symm.trans (congrFun h j))
  · intro h
    exact funext fun i => pair_inactive (fun a => a.2 (h i))

theorem pair_smul (g : Fin d → F) (x : Cube d) : pair (g • x) = g • pair x := by
  have hp (i : Fin d) : partner ((g • x) i) = (g • x) i ↔ partner (x i) = x i := by
    change partner (g i • x i) = g i • x i ↔ _
    rw [partner_smul]
    exact ⟨fun e => by simpa using congrArg ((g i)⁻¹ • ·) e,congrArg (g i • ·)⟩
  have ha (i : Fin d) : Active (g • x) i ↔ Active x i := by
    simp only [Active,Before,Ne,hp]
  funext i
  change pair (g • x) i = g i • pair x i
  by_cases h : Active x i
  · rw [pair_active ((ha i).mpr h),pair_active h]
    rfl
  · rw [pair_inactive (mt (ha i).mp h),pair_inactive h]
    rfl

def Boundary (x y : Cube d) := ∃ i, Facet (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

theorem pair_cases (x : Cube d) : pair x = x ∨ Boundary x (pair x) ∨ Boundary (pair x) x := by
  by_cases h : pair x = x
  · exact .inl h
  rw [pair_fixed] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi⟩ := active_exists hj
  have hs : ∀ j, j ≠ i → pair x j = x j :=
    fun j e => pair_inactive (fun k => e (active_unique k hi))
  rcases partner_cases (x i) with h|h|h
  · exact (hi.2 h).elim
  · exact .inr (.inl ⟨i,by rw [pair_active hi];exact h,fun j e => (hs j e).symm⟩)
  · exact .inr (.inr ⟨i,by rw [pair_active hi];exact h,hs⟩)

theorem boundary_smul (g : Fin d → F) (h : Boundary x y) : Boundary (g • x) (g • y) := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i, facet_smul (g i) hi,fun j hj => congrArg (g j • ·) (e j hj)⟩

def degree (x : Cube d) := ∑ i, dim (x i).word

theorem degree_boundary (h : Boundary x y) : degree x = degree y + 1 := by
  obtain ⟨i,hi,e⟩ := h
  unfold degree
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => dim (y j).word) (Finset.mem_univ i)]
  have k : ∑ j ∈ Finset.univ.erase i, dim (x j).word =
      ∑ j ∈ Finset.univ.erase i, dim (y j).word :=
    Finset.sum_congr rfl (fun j hj => by rw [e j (Finset.mem_erase.mp hj).1])
  rw [k,facet_dim hi]
  omega

/-- A matched upper incidence is reversed. Every other facet
incidence retains the downward orientation. -/
def Step (x y : Cube d) := (Boundary x y ∧ pair x ≠ y) ∨ (Boundary y x ∧ pair y = x)

open Classical in
def score (x : Cube d) (i : Fin d) :=
  if Before x i then rank (x i) else (0,dim (x i).word)

def Earlier (a b : Fin d → ℕ × ℕ) : Prop := Pi.Lex (· < ·) Decrease a b

theorem earlier_wf (d : ℕ) : WellFounded (Earlier (d:=d)) := by
  induction d with
  | zero =>
    constructor
    intro x
    exact .intro x (fun _ h => by obtain ⟨i,_⟩ := h; exact Fin.elim0 i)
  | succ d ih =>
    let f (x : Fin (d+1) → ℕ × ℕ) := (x 0,fun i : Fin d => x i.succ)
    have w : WellFounded Decrease := WellFounded.prod_lex wellFounded_lt wellFounded_lt
    apply (InvImage.wf f (w.prod_lex ih)).mono
    rintro x y ⟨i,he,hi⟩
    cases i using Fin.cases with
    | zero => exact Prod.Lex.left _ _ hi
    | succ i =>
      have h : x 0 = y 0 := he 0 (lt_of_le_of_ne (Fin.zero_le _) i.succ_ne_zero.symm)
      change Prod.Lex _ _ (x 0,_) (y 0,_)
      rw [h]
      exact .right _ ⟨i,fun j e => he j.succ (Fin.succ_lt_succ_iff.mpr e),hi⟩

theorem score_agree {i : Fin d} (e : ∀ j, j ≠ i → x j = y j) :
    ∀ j, j < i → score x j = score y j := by
  intro j hj
  have h : Before x j ↔ Before y j := by
    unfold Before
    exact forall_congr' fun k => forall_congr' fun hk => by rw [e k (hk.trans hj).ne]
  unfold score
  simp only [e j hj.ne]
  split <;> split <;> first | rfl | tauto

theorem before_agree {i : Fin d} (e : ∀ j, j ≠ i → x j = y j) : Before x i ↔ Before y i :=
  forall_congr' fun k => forall_congr' fun hk => by rw [e k hk.ne]

theorem score_step (h : Step x y) : Earlier (score y) (score x) := by
  rcases h with ⟨⟨i,hf,e⟩,hp⟩|⟨⟨i,hf,e⟩,hp⟩
  · refine ⟨i,fun j hj => (score_agree e j hj).symm,?_⟩
    by_cases ha : Before x i
    · have hb := (before_agree e).mp ha
      simp only [score,ite_eq_left ha,ite_eq_left hb]
      apply decrease_unpaired hf
      intro k
      have ai : Active x i := ⟨ha,by
        intro he
        have he' : x i = y i := he.symm.trans k
        have hh := facet_dim hf
        rw [he'] at hh
        omega⟩
      apply hp
      funext j
      by_cases hj : j = i
      · subst j; exact (pair_active ai).trans k
      · exact (pair_inactive (fun h' => hj (active_unique h' ai))).trans (e j hj)
    · have hb := mt (before_agree e).mpr ha
      simp only [score,ite_eq_right ha,ite_eq_right hb]
      exact .right _ (Nat.lt_of_succ_le (facet_dim hf).ge)
  · refine ⟨i,score_agree e,?_⟩
    have ai : Active y i := by
      by_contra a
      have he : x i = y i := (congrFun hp i).symm.trans (pair_inactive a)
      have hh := facet_dim hf
      rw [he] at hh
      omega
    have ha := ai.1
    have hb := (before_agree e).mp ha
    simp only [score,ite_eq_left ha,ite_eq_left hb]
    exact decrease_paired hf ((pair_active ai).symm.trans (congrFun hp i))

theorem acyclic (d : ℕ) : WellFounded (fun y x : Cube d => Step x y) :=
  (InvImage.wf score (earlier_wf d)).mono (fun _ _ h => score_step h)

theorem cube_free (g : Fin d → F) (x : Cube d) (h : g • x = x) : g = 1 :=
  funext fun i => Cell.free (g i) (x i) (congrFun h i)

/-- Ranks are constant on group orbits, so even a path which closes
only modulo the action is ruled out. -/
theorem score_smul (g : Fin d → F) (x : Cube d) : score (g • x) = score x := by
  funext i
  have h : Before (g • x) i ↔ Before x i := by
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    change partner (g j • x j) = g j • x j ↔ _
    rw [partner_smul]
    exact ⟨fun e => by simpa using congrArg ((g j)⁻¹ • ·) e,congrArg (g j • ·)⟩
  unfold score
  split <;> split <;> first | rfl | tauto

abbrev CriticalThrough (d n : ℕ) := {x : Cube d // pair x = x ∧ degree x ≤ n}

theorem dim_bound (n : ℕ) (h : degree x ≤ n) (i : Fin d) : dim (x i).word ≤ n :=
  (Finset.single_le_sum (f:=fun j => dim (x j).word) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans h

theorem critical_height_bound (n : ℕ) (a : CriticalThrough d n) (i : Fin d) :
    height (a.val i).vertex ≤ 3*n+1 := by
  have h : mate (a.val i).word = (a.val i).word :=
    congrArg Cell.word ((pair_fixed _).mp a.property.1 i)
  obtain ⟨b,hb⟩ := (critical_iff _).mp h
  have e := (critical_data (dim (a.val i).word) b).2.2
  rw [← (a.val i).size,hb,e]
  have := dim_bound _ a.property.2 i
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

/-- A label in each factor consists of a degree at most n and a
one-bit choice. Thus at most (2(n+1))^d orbits survive through degree n. -/
theorem critical_codes (d n : ℕ) :
    ∃ code : CriticalThrough d n → (Fin d → Fin (n+1) × Bool),
      ∀ a b, code a = code b → ∃ g : Fin d → F, g • a.val = b.val := by
  have h (a : CriticalThrough d n) (i : Fin d) :
      ∃ b, (a.val i).word = critical (dim (a.val i).word) b :=
    (critical_iff _).mp (congrArg Cell.word ((pair_fixed _).mp a.property.1 i))
  choose c hc using h
  let m (a : CriticalThrough d n) (i : Fin d) : Fin (n+1) :=
    ⟨_,Nat.lt_succ_of_le (dim_bound n a.property.2 i)⟩
  refine ⟨fun a i => (m a i,c a i),?_⟩
  intro a b e
  have hs (i : Fin d) : ∃ g : F, g • a.val i = b.val i := by
    apply transitive_word
    have h' : dim (a.val i).word = dim (b.val i).word :=
      congrArg Fin.val (congrArg Prod.fst (congrFun e i))
    have k : c a i = c b i := congrArg Prod.snd (congrFun e i)
    exact (hc a i).trans ((congrArg₂ critical h' k).trans (hc b i).symm)
  choose g hg using hs
  exact ⟨g,funext hg⟩

theorem critical_orbits (d n : ℕ) :
    Few (fun a b : CriticalThrough d n => ∃ g : Fin d → F, g • a.val = b.val) := by
  obtain ⟨c,hc⟩ := critical_codes d n
  exact few_of_code c hc

end Product

/-! ### Initial cubes below an arbitrary refinement -/

def start : I := ⟨0,le_rfl,show (0:ℚ) ≤ 1 from zero_le_one⟩
def finish : I := ⟨1,show (0:ℚ) ≤ 1 from zero_le_one,le_rfl⟩

theorem lo_mono : StrictMono lo := by
  intro x y h
  change ((lo x).val:ℚ) < ((lo y).val:ℚ)
  rw [lo_val,lo_val]
  exact div_lt_div_of_pos_right h (by norm_num)

theorem hi_mono : StrictMono hi := fun _ _ h => rightAffine.strictMono h

theorem half_join : lo finish = hi start := by
  apply Subtype.ext
  apply Subtype.ext
  rw [lo_val,hi_val]
  change (1:ℚ)/2 = (1+0)/2
  ring

inductive Ordered : Row → Prop
  | nil : Ordered []
  | cons {c : Leaf} {r : Row} : StrictMono c →
      (∀ d ∈ r, c finish ≤ d start) → Ordered r → Ordered (c :: r)

theorem Split.start_mono {a : D} (e : Split r s) (h : ∀ x ∈ r, a ≤ x start)
    (hr : Ordered r) : ∀ x ∈ s, a ≤ x start := by
  induction e with
  | first =>
    cases hr with
    | cons hm _ _ =>
      rw [List.forall_mem_cons] at h
      rw [List.forall_mem_cons,List.forall_mem_cons]
      exact ⟨h.1.trans (hm.monotone (lo start).property.1),
        h.1.trans (hm.monotone (hi start).property.1),h.2⟩
  | next _ _ ih =>
    cases hr with
    | cons _ _ ho =>
      rw [List.forall_mem_cons] at h ⊢
      exact ⟨h.1,ih h.2 ho⟩

theorem Split.ordered (e : Split r s) (h : Ordered r) : Ordered s := by
  induction e with
  | first =>
    cases h with
    | cons hm hb ho =>
      refine .cons (hm.comp lo_mono) ?_ (.cons (hm.comp hi_mono) ?_ ho)
      · rw [List.forall_mem_cons]
        exact ⟨(congrArg _ half_join).le,
          fun d hd => (hm.monotone (lo finish).property.2).trans (hb d hd)⟩
      · exact fun d hd => (hm.monotone (hi finish).property.2).trans (hb d hd)
  | next _ e ih =>
    cases h with
    | cons hm hb ho => exact .cons hm (e.start_mono hb ho) (ih ho)

theorem ordered_expands (h : Ordered r) (e : Expands r s) : Ordered s := by
  induction e with
  | refl => exact h
  | tail _ h ih => exact h.ordered ih

theorem ordered_vertex (x : Vertex) : Ordered x.leaves := by
  obtain ⟨g,hg⟩ := x.valid
  exact ordered_expands (.cons (fun _ _ h => g.val.strictMono h) (by simp) .nil) hg

theorem expands_start {a : D} (h : Ordered r) (e : Expands r s)
    (h' : ∀ x ∈ r, a ≤ x start) : ∀ x ∈ s, a ≤ x start := by
  induction e with
  | refl => exact h'
  | tail e k ih => exact k.start_mono ih (ordered_expands h e)

theorem expands_finish {a : D} (h : Ordered r) (e : Expands r s)
    (h' : ∀ x ∈ r, x finish ≤ a) : ∀ x ∈ s, x finish ≤ a := by
  induction e with
  | refl => exact h'
  | tail e k ih =>
    have ho := ordered_expands h e
    clear h h' e
    induction k with
    | first =>
      cases ho with
      | cons hm _ _ =>
        rw [List.forall_mem_cons] at ih
        rw [List.forall_mem_cons,List.forall_mem_cons]
        exact ⟨(hm.monotone (lo finish).property.2).trans ih.1,
          (hm.monotone (hi finish).property.2).trans ih.1,ih.2⟩
    | next _ _ hk =>
      cases ho with
      | cons _ _ h =>
        rw [List.forall_mem_cons] at ih ⊢
        exact ⟨ih.1,hk ih.2 h⟩

theorem ordered_strict (h : Ordered r) : ∀ c ∈ r, c start < c finish := by
  induction h with
  | nil => simp
  | cons hm _ _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨hm (show (0:ℚ) < 1 from zero_lt_one),ih⟩

theorem Split.appendLeft (a : Row) (h : Split r s) : Split (a ++ r) (a ++ s) := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact .next _ ih

theorem Split.appendRight (a : Row) (h : Split r s) : Split (r ++ a) (s ++ a) := by
  induction h with
  | first => exact .first _ _
  | next _ _ ih => exact .next _ ih

theorem expand_append {a b : Row} (h : Expands r s) (k : Expands a b) :
    Expands (r ++ a) (s ++ b) :=
  (ReflTransGen.lift (· ++ a) (fun _ _ => Split.appendRight a) _ _ h).trans
    (ReflTransGen.lift (s ++ ·) (fun _ _ => Split.appendLeft s) _ _ k)

theorem Split.append_cases {a b : Row} (h : Split (a ++ b) s) :
    (∃ u, Split a u ∧ s = u ++ b) ∨ (∃ v, Split b v ∧ s = a ++ v) := by
  induction a generalizing s with
  | nil => exact .inr ⟨_,h,rfl⟩
  | cons c a ih =>
    rw [List.cons_append] at h
    cases h with
    | first => exact .inl ⟨_,.first _ _,rfl⟩
    | next _ e =>
      rcases ih e with ⟨u,h,rfl⟩|⟨v,h,rfl⟩
      · exact .inl ⟨_,.next c h,rfl⟩
      · exact .inr ⟨_,h,rfl⟩

theorem expand_parts {a b : Row} (h : Expands (a ++ b) s) :
    ∃ u v, Expands a u ∧ Expands b v ∧ s = u ++ v := by
  induction h with
  | refl => exact ⟨_,_,.refl,.refl,rfl⟩
  | tail _ e ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := ih
    rcases e.append_cases with ⟨q,h,rfl⟩|⟨q,h,rfl⟩
    · exact ⟨_,_,hu.tail h,hv,rfl⟩
    · exact ⟨_,_,hu,hv.tail h,rfl⟩

theorem part_filter {c : Leaf} {a b : Row} (h : Ordered (c :: r))
    (ha : Expands [c] a) (hb : Expands r b) :
    (a ++ b).filter (fun d => decide (d start < c finish)) = a := by
  cases h with
  | cons hm h ho =>
    have hc : Ordered [c] := .cons hm (by simp) .nil
    have hl : ∀ x ∈ a, x finish ≤ c finish := expands_finish hc ha (by simp)
    have hu : ∀ x ∈ b, c finish ≤ x start := expands_start ho hb h
    rw [List.filter_append,List.filter_eq_self.mpr (fun d hd =>
      decide_eq_true ((ordered_strict (ordered_expands hc ha) _ hd).trans_le (hl d hd))),
      List.filter_eq_nil_iff.mpr (fun d hd =>
        fun e => (hu d hd).not_gt (of_decide_eq_true e)),List.append_nil]

theorem compare_parts {c : Leaf} {a b a' b' : Row} (h : Ordered (c :: r))
    (ha : Expands [c] a) (hb : Expands r b) (ha' : Expands [c] a') (hb' : Expands r b')
    (he : Expands (a ++ b) (a' ++ b')) : Expands a a' ∧ Expands b b' := by
  obtain ⟨p,q,hp,hq,e⟩ := expand_parts he
  have h1 := part_filter h ha' hb'
  rw [e,part_filter h (ha.trans hp) (hb.trans hq)] at h1
  subst p
  have h2 := List.append_cancel_left e
  exact ⟨hp,h2.symm ▸ hq⟩

def piece (b : Bool) (c : Leaf) : Row := if b then [c ∘ lo,c ∘ hi] else [c]

theorem lay_cons (b : Bool) (w : Word) (c : Leaf) (r : Row) :
    lay (b :: w) (c :: r) = piece b c ++ lay w r := by cases b <;> rfl

theorem piece_expands (b : Bool) (c : Leaf) : Expands [c] (piece b c) := by
  cases b
  · exact .refl
  · exact .single (.first _ _)

theorem expands_piece_iff (a b : Bool) (c : Leaf) :
    Expands (piece a c) (piece b c) ↔ a ≤ b := by
  cases a <;> cases b
  · exact ⟨fun _ => le_rfl, fun _ => .refl⟩
  · exact ⟨fun _ => by decide, fun _ => piece_expands true _⟩
  · exact ⟨fun h => by have hh : 2 ≤ 1 := length_le h; omega,
      fun h => by exact (show ¬ true ≤ false by decide).elim h⟩
  · exact ⟨fun _ => le_rfl, fun _ => .refl⟩

theorem first_piece (c : Leaf) (h : Expands [c] r) :
    ∃ b : Bool, Expands (piece b c) r ∧
      ∀ a, Expands (piece a c) r → Expands (piece a c) (piece b c) := by
  rcases h.cases_head with e|⟨s,e,he⟩
  · subst r
    exact ⟨false,.refl, fun _ he => he⟩
  · cases e with
    | first =>
      exact ⟨true,he,fun a _ => (expands_piece_iff a true _).mpr (by cases a <;> decide)⟩
    | next _ h => cases h

theorem initial_cube (ho : Ordered r) (h : Expands r s) :
    ∃ w : Word, w.length = r.length ∧ Expands (lay w r) s ∧
      ∀ v : Word, v.length = r.length → Expands (lay v r) s → Expands (lay v r) (lay w r) := by
  induction r generalizing s with
  | nil =>
    refine ⟨[],rfl,h,?_⟩
    rintro (_|v) hv _
    · exact .refl
    · simp at hv
  | cons c r ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := expand_parts (a:=[c]) (b:=r) h
    have hr : Ordered r := by cases ho with | cons _ _ e => exact e
    obtain ⟨d,hd,hd'⟩ := first_piece c ha
    obtain ⟨w,hw,he,he'⟩ := ih hr hb
    refine ⟨d :: w,by simpa using hw,by rw [lay_cons];exact expand_append hd he,?_⟩
    rintro (_|z) hz h'
    · simp at hz
    rw [lay_cons,lay_cons]
    rw [lay_cons] at h'
    simp only [List.length_cons,Nat.succ.injEq] at hz
    obtain ⟨e,f⟩ := compare_parts ho (piece_expands _ c) (lay_expands hz) ha hb h'
    exact expand_append (hd' z e) (he' _ hz f)

theorem empty_expands (h : Expands [] r) : r = [] := by
  rcases h.cases_head with e|⟨q,e,_⟩
  · exact e.symm
  · cases e

/-- Every intermediate row in a single cube is itself obtained by
a simultaneous expansion. Compare individual tiles separately. -/
theorem between_lay (ho : Ordered r) (h : Expands r s)
    (hw : w.length = r.length) (k : Expands s (lay w r)) :
    ∃ u : Word, u.length = r.length ∧ lay u r = s := by
  induction r generalizing s w with
  | nil => exact ⟨[],rfl,(empty_expands h).symm⟩
  | cons c r ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := expand_parts (a:=[c]) (b:=r) h
    have hr : Ordered r := by cases ho with | cons _ _ e => exact e
    cases w with
    | nil => simp at hw
    | cons d w =>
      simp only [List.length_cons,Nat.succ.injEq] at hw
      rw [lay_cons] at k
      obtain ⟨h₁,h₂⟩ := compare_parts ho ha hb (piece_expands _ _) (lay_expands hw) k
      obtain ⟨u,hu,he⟩ := ih hr hb hw h₂
      have hs : ∃ e, piece e c = a := by
        rcases le_or_gt a.length 1 with h|h
        · exact ⟨false,eq_of_length ha h⟩
        · refine ⟨d,(eq_of_length h₁ ?_).symm⟩
          have : (piece d c).length ≤ 2 := by cases d <;> simp [piece]
          omega
      obtain ⟨e,he'⟩ := hs
      exact ⟨e :: u,by simpa using hu,by rw [lay_cons,he',he]⟩

/-- Turn a word into its Boolean coordinates. -/
def bits (w : Word) : ℕ → Bool := fun i => w[i]?.getD false

theorem lay_le_iff (ho : Ordered r) (hu : u.length = r.length) (hv : v.length = r.length) :
    Expands (lay u r) (lay v r) ↔ ∀ i, bits u i ≤ bits v i := by
  induction r generalizing u v with
  | nil =>
    obtain rfl : u = [] := List.length_eq_zero_iff.mp hu
    obtain rfl : v = [] := List.length_eq_zero_iff.mp hv
    exact ⟨fun _ _ => le_rfl,fun _ => .refl⟩
  | cons c r ih =>
    have hr : Ordered r := by cases ho with | cons _ _ e => exact e
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.length_cons,Nat.succ.injEq] at hu hv
        rw [lay_cons,lay_cons]
        constructor
        · intro h
          obtain ⟨k,e⟩ := compare_parts ho (piece_expands a c) (lay_expands hu)
            (piece_expands b c) (lay_expands hv) h
          rintro (_|i)
          · exact (expands_piece_iff a b c).mp k
          · exact (ih hr hu hv).mp e i
        · intro h
          exact expand_append ((expands_piece_iff a b c).mpr (h 0))
            ((ih hr hu hv).mpr (fun i => h (i+1)))

def Elementary (x y : Vertex) : Prop :=
  ∃ (w : Word) (h : w.length = height x), expandAt w x h = y

theorem elementary_le {x y : Vertex} (h : Elementary x y) : x ≤ y := by
  obtain ⟨w,p,rfl⟩ := h
  exact lay_expands p

theorem split_elementary (h : Split r s) :
    ∃ w : Word, w.length = r.length ∧ lay w r = s := by
  have zeros (l : Row) : lay (List.replicate l.length false) l = l := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [List.replicate_succ,lay,ih]
  induction h with
  | first c r => exact ⟨true :: List.replicate r.length false,by simp,by simp [lay,zeros]⟩
  | next c _ ih =>
    obtain ⟨w,p,h⟩ := ih
    exact ⟨false :: w,by simpa using p,by simp [lay,h]⟩

/-- The ascending link of every nonterminal vertex inside a past cone
has a greatest vertex. This is the cone calculation used to collapse
the bounded past of a vertex. -/
theorem ascending_cone {x y : Vertex} (h : x < y) :
    ∃ z, IsGreatest {t | x < t ∧ Elementary x t ∧ t ≤ y} z := by
  obtain ⟨w,p,he,hg⟩ := initial_cube (ordered_vertex x) (s:=y.leaves) h.le
  let z := expandAt w x p
  have hxz : Elementary x z := ⟨w,p,rfl⟩
  have greatest (t : Vertex) (ht : Elementary x t) (hy : t ≤ y) : t ≤ z := by
    obtain ⟨v,hv,rfl⟩ := ht
    exact hg v hv hy
  refine ⟨z,⟨?_,hxz,he⟩,fun t ht => greatest t ht.2.1 ht.2.2⟩
  rcases (show Expands x.leaves y.leaves from h.le).cases_head with e|⟨q,hq,k⟩
  · exact (h.ne (leaves_injective e)).elim
  obtain ⟨v,hv,ev⟩ := split_elementary hq
  subst q
  apply lt_of_lt_of_le _ (greatest (expandAt v x hv) ⟨_,_,rfl⟩ k)
  exact lt_of_le_not_ge (lay_expands hv) (fun e => by
    have h' := length_le e
    change (lay v x.leaves).length ≤ x.leaves.length at h'
    rw [hq.length] at h'
    omega)

end
end Schesler.DyadicAction.Forest
