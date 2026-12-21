/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

import all CubeFill
public import CubeFill
public import CubeAction

@[expose] public section

/-!
# Reduction to finite induced graphs

A finite set of directions gives an Artin group retract. Its retraction takes
each cube to a cube, possibly of lower dimension, and hence acts on the
subdivided skeleta. Compactness permits a choice on which the given sphere
is fixed. This reduces the connectivity used in Proposition 3 to that for
finite graphs.
-/

open Function Finset
namespace Schesler.Short
noncomputable section
open Wall FlagSpace
open scoped Classical

namespace Cubes

variable {H J V W : Type} [Group H] [Group J]
  (L : GraphAction H V) (K : GraphAction J W)

private theorem box_insert {a : V × Bool} {s : Finset (V × Bool)}
    (ha : a ∉ s) (hs : Compatible L (insert a s)) (x : RAAG L) :
    box L x (insert a s) = box L x s ∪ box L (x * Wall.step L a) s := by
  ext y
  rw [mem_union,mem_box_iff,mem_box_iff,mem_box_iff]
  constructor
  · rintro ⟨u,hu,rfl⟩
    by_cases h : a ∈ u
    · right
      have h' : u.erase a ⊆ s := by
        intro b hb
        obtain ⟨e,hb⟩ := mem_erase.mp hb
        exact (mem_insert.mp (hu hb)).resolve_left e
      refine ⟨u.erase a,h',?_⟩
      rw [mul_assoc,← word_insert L (hs.subset (insert_subset_insert a h')) (notMem_erase _ _),
        insert_erase h]
    · exact .inl ⟨u,fun b hb => (mem_insert.mp (hu hb)).resolve_left
        (fun e => h (e ▸ hb)),rfl⟩
  · rintro (⟨u,h,rfl⟩|⟨u,h,rfl⟩)
    · exact ⟨u,h.trans (subset_insert _ _),rfl⟩
    · have hu := insert_subset_insert (a:=a) h
      exact ⟨insert a u,hu,by rw [word_insert L (hs.subset hu) (fun e => ha (h e)),mul_assoc]⟩

/-- A signed direction either collapses or survives as one signed direction.
Directions spanning a square still span a square when they both survive. -/
structure Cubical (φ : RAAG L →* RAAG K) where
  survives : V × Bool → W × Bool → Prop
  edge : ∀ {a b c d}, survives a c → survives b d →
    L.edge a.1 b.1 → K.edge c.1 d.1
  onStep : ∀ a, φ (Wall.step L a) = 1 ∨ ∃ c, survives a c ∧ φ (Wall.step L a) = Wall.step K c

variable {L K} {φ : RAAG L →* RAAG K}

/-- Image of a commuting cube, keeping track of the surviving directions.
No choice of a canonical order on the generators is needed. -/
theorem Cubical.onBox (p : Cubical L K φ) {s : Finset (V × Bool)} (hs : Compatible L s) :
    ∃ t : Finset (W × Bool), Compatible K t ∧ t.card ≤ s.card ∧
      (∀ c ∈ t, ∃ a ∈ s, p.survives a c) ∧
      ∀ x, (box L x s).image φ = box K (φ x) t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Compatible],by simp,by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t,ht,ct,dt,et⟩ := ih (hs.subset (subset_insert _ _))
    rcases p.onStep a with e|⟨c,hc,e⟩
    · refine ⟨t,ht,ct.trans (card_le_card (subset_insert a s)),?_,?_⟩
      · intro d hd
        obtain ⟨b,hb,hbd⟩ := dt d hd
        exact ⟨b,mem_insert_of_mem hb,hbd⟩
      intro x
      rw [box_insert L ha hs,image_union,et,et,map_mul,e,mul_one,union_self]
    have ec (d) (hd : d ∈ t) : K.edge c.1 d.1 := by
      obtain ⟨b,hb,hbd⟩ := dt d hd
      exact p.edge hc hbd (hs _ (mem_insert_self _ _) _ (mem_insert_of_mem hb)
        (fun he => ha (he.symm ▸ hb)))
    have nc : c ∉ t := fun h => K.irr _ (ec _ h)
    have hct : Compatible K (insert c t) := by
      intro u hu v hv ne
      rcases mem_insert.mp hu with eu|hu1 <;> rcases mem_insert.mp hv with ev|hv1
      · exact (ne (eu.trans ev.symm)).elim
      · rw [eu]; exact ec _ hv1
      · rw [ev]; exact K.sym _ _ (ec _ hu1)
      · exact ht u hu1 v hv1 ne
    refine ⟨insert c t,hct,?_,?_,?_⟩
    · rw [card_insert_of_notMem ha,card_insert_of_notMem nc]
      exact Nat.succ_le_succ ct
    · intro d hd
      rcases mem_insert.mp hd with rfl|hd
      · exact ⟨a,mem_insert_self _ _,hc⟩
      obtain ⟨b,hb,hbd⟩ := dt d hd
      exact ⟨b,mem_insert_of_mem hb,hbd⟩
    · intro x
      rw [box_insert L ha hs,image_union,et,et,map_mul,e,box_insert K nc hct]

theorem Cubical.onFaces (p : Cubical L K φ) (m : ℕ) (C D : Finset (RAAG L))
    (h : Faces L m C D) : Faces K m (C.image φ) (D.image φ) := by
  have send (B : Finset (RAAG L)) (hb : IsBox L m B) : IsBox K m (B.image φ) := by
    obtain ⟨x,s,hs,cs,rfl⟩ := hb
    obtain ⟨t,ht,ct,_,et⟩ := p.onBox hs
    exact ⟨φ x,t,ht,ct.trans cs,et _⟩
  exact ⟨send C h.1,send D h.2.1,h.2.2.imp image_subset_image image_subset_image⟩

variable (L) (s : Finset V)

/-- The induced graph on a finite vertex set. We use only its Artin kernel,
so the auxiliary graph action is trivial. -/
def induced : GraphAction H s where
  edge a b := L.edge a.val b.val
  sym _ _ := L.sym _ _
  irr _ := L.irr _
  act _ a := a
  one _ := rfl
  mul _ _ _ := rfl
  preserve _ _ _ h := h

def includeArtin : RAAG (induced L s) →* RAAG L :=
  PresentedGroup.toGroup (f:=fun v : s => letter L v.val) (by
    rintro r ⟨a,b,he,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    exact commute_letter L he)

theorem include_letter (a : s) : includeArtin L s (letter (induced L s) a) = letter L a.val :=
  PresentedGroup.toGroup.of _

def projectLetter (v : V) : RAAG (induced L s) :=
  if h : v ∈ s then letter (induced L s) ⟨v,h⟩ else 1

def projectArtin : RAAG L →* RAAG (induced L s) :=
  PresentedGroup.toGroup (f:=projectLetter L s) (by
    rintro r ⟨a,b,he,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · simp only [projectLetter,dite_eq_left ha,dite_eq_left hb]
        exact commute_letter (induced L s) he
      · simp [projectLetter,hb]
    · simp [projectLetter,ha])

theorem project_letter (a : V) : projectArtin L s (letter L a) = projectLetter L s a :=
  PresentedGroup.toGroup.of _

theorem retract : (projectArtin L s).comp (includeArtin L s) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  change projectArtin L s (includeArtin L s (letter (induced L s) a)) = letter (induced L s) a
  rw [include_letter,project_letter,projectLetter,dite_eq_left a.property]

theorem include_injective : Injective (includeArtin L s) :=
  LeftInverse.injective (g:=projectArtin L s) fun a =>
    DFunLike.congr_fun (retract L s) a

def includeCubical : Cubical (induced L s) L (includeArtin L s) where
  survives a b := b = (a.1.val,a.2)
  edge := by rintro _ _ _ _ rfl rfl h; exact h
  onStep a := by
    right
    refine ⟨(a.1.val,a.2),rfl,?_⟩
    rcases a with ⟨a,_|_⟩ <;> simp [Wall.step,include_letter]

def projectCubical : Cubical L (induced L s) (projectArtin L s) where
  survives a b := a = (b.1.val,b.2)
  edge := by rintro _ _ _ _ rfl rfl h; exact h
  onStep a := by
    by_cases h : a.1 ∈ s
    · refine .inr ⟨(⟨a.1,h⟩,a.2),rfl,?_⟩
      rcases a with ⟨a,_|_⟩ <;> simp_all [Wall.step,project_letter,projectLetter]
    · left
      rcases a with ⟨a,_|_⟩ <;> simp_all [Wall.step,project_letter,projectLetter]

/-- Every corner is represented by a finite word. Any larger alphabet than
the letters of that word also suffices. -/
theorem word_support (x : RAAG L) :
    ∃ S : Finset V, ∀ s : Finset V, S ⊆ s →
      includeArtin L s (projectArtin L s x) = x := by
  obtain ⟨n,h⟩ := exists_path L x
  induction h with
  | one => exact ⟨∅,fun _ _ => by simp⟩
  | snoc _ a ih =>
    obtain ⟨S,hS⟩ := ih
    refine ⟨insert a.1 S,fun t ht => ?_⟩
    have ha : a.1 ∈ t := ht (mem_insert_self _ _)
    rw [map_mul,map_mul,hS _ (fun _ h => ht (mem_insert_of_mem h))]
    have he : includeArtin L t (projectArtin L t (letter L a.1)) = letter L a.1 := by
      rw [project_letter,projectLetter,dite_eq_left ha,include_letter]
    unfold Wall.step
    split <;> simp only [map_inv,he]

/-- Finite support in the subdivision means finitely many cubes. Choose
a common alphabet for all their corners. It is enough to preserve the
corners because each cube is represented by its set of vertices. -/
theorem common_alphabet (B : Finset (Finset (RAAG L))) :
    ∃ s : Finset V, ∀ C ∈ B, (C.image (projectArtin L s)).image (includeArtin L s) = C := by
  choose S hS using word_support L
  let A := B.biUnion id
  let T := A.biUnion S
  refine ⟨T,fun C hC => ?_⟩
  rw [image_image]
  refine (image_congr (g:=id) ?_).trans image_id
  intro x hx
  have ha : x ∈ A := mem_biUnion.mpr ⟨C,hC,hx⟩
  exact hS x T (fun _ h => mem_biUnion.mpr ⟨x,ha,h⟩)

/-- A compact family of points in the realization is fixed by first
projecting to one finite induced graph and then including it again. -/
theorem compact_alphabet (m : ℕ) {X : Set (Realization (Faces L m))} (hX : IsCompact X) :
    ∃ s : Finset V, ∀ y ∈ X,
      relabel _ ((includeCubical L s).onFaces m)
        (relabel _ ((projectCubical L s).onFaces m) y) = y := by
  let _ := cubeOrder L
  obtain ⟨B,hB⟩ := compact_support hX
  obtain ⟨T,hT⟩ := common_alphabet L B
  refine ⟨T,fun y hy => FlagSpace.ext fun f => ?_⟩
  change y.eval (fun C => f ((C.image (projectArtin L T)).image (includeArtin L T))) = y.eval f
  rw [← eval_supp,← eval_supp y f]
  exact sum_congr rfl fun C hc => by rw [hT C (hB _ hy hc)]

/-- Reduction to the finite-graph theorem. The sphere factors through
a finite graph before the contraction is chosen. The disk, too, can
therefore be taken in the same embedded subcomplex. -/
theorem from_finite_graphs (m : ℕ)
    (finite_case : ∀ {X : Type} [Finite X] (K : GraphAction H X),
      Fills m (Set.univ : Set (Realization (Faces K m))) Set.univ) :
    Fills m (Set.univ : Set (Realization (Faces L m))) Set.univ := by
  intro k hk f cf _
  obtain ⟨T,hT⟩ := compact_alphabet L m (isCompact_range cf)
  have cp := relabel_continuous _ ((projectCubical L T).onFaces m)
  have ci := relabel_continuous _ ((includeCubical L T).onFaces m)
  obtain ⟨b,U,cU,e0,e1,_⟩ := finite_case (induced L T) k hk _ (cp.comp cf)
    (fun _ => Set.mem_univ _)
  let i := relabel _ ((includeCubical L T).onFaces m)
  exact ⟨i b,i ∘ U,ci.comp cU,
    fun x => (congrArg i (e0 x)).trans (hT _ (Set.mem_range_self x)),
    fun x => congrArg i (e1 x),fun _ => Set.mem_univ _⟩

end Cubes

/-- With only finitely many signed directions, the endpoints of all words
of length at most a fixed radius fit in a finite set. -/
private theorem ball_bound {H V : Type} [Group H] [Finite V] (L : GraphAction H V) (r : ℕ) :
    ∃ B : Finset (RAAG L), ∀ x k, Wall.Path L x k → k ≤ r → x ∈ B := by
  let _ := Fintype.ofFinite V
  induction r with
  | zero =>
    refine ⟨{1},fun x k p h => ?_⟩
    cases p with
    | one => exact mem_singleton_self _
    | snoc _ _ => omega
  | succ r ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨insert 1 (B.biUnion fun x => univ.image (fun a => x * Wall.step L a)),?_⟩
    intro x k p h
    cases p with
    | one => exact mem_insert_self _ _
    | @snoc y n q a =>
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨y,hB _ _ q (Nat.le_of_succ_le_succ h),mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩)

/-- On a finite graph, a word ball containing all prescribed vertices is a
finite ideal for the descending-link argument. -/
private theorem ball_ideal {H V : Type} [Group H] [Finite V] (L : GraphAction H V)
    (B : Finset (RAAG L)) : ∃ A, Ideal L A ∧ B ⊆ A := by
  let r := B.sup (Wall.length L)
  obtain ⟨D,hD⟩ := ball_bound L r
  let A := D.filter (fun x => Wall.length L x ≤ r)
  have mem (x : RAAG L) : x ∈ A ↔ Wall.length L x ≤ r :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hD x _ (minimal L x) h,h⟩⟩
  refine ⟨A,⟨(mem 1).mpr (by rw [length_one]; exact Nat.zero_le _),?_⟩,?_⟩
  · intro x hx a ha
    exact (mem _).mpr (le_trans (le_of_lt ha) ((mem x).mp hx))
  · intro x hx
    exact (mem _).mpr (le_sup hx)

/-- The finite-graph skeleton theorem. The descending-link argument is
used only inside the finite word ball of the finite graph. -/
theorem finite_cube_fills {H V : Type} [Group H] [Finite V] (L : GraphAction H V) (m : ℕ) :
    Fills m (Set.univ : Set (Realization (Faces L m))) Set.univ := by
  let _ := cubeOrder L
  cases m with
  | zero => exact fun k hk => (Nat.not_lt_zero _ hk).elim
  | succ m =>
    intro k hk f cf _
    obtain ⟨B,hB⟩ := compact_support (isCompact_range cf)
    obtain ⟨A,ha,sub⟩ := ball_ideal L (B.biUnion id)
    have s (t) (C) (hc : C ∈ supp (f t)) : C ⊆ A := fun _ he =>
      sub (mem_biUnion.mpr ⟨C,hB _ (Set.mem_range_self t) hc,he⟩)
    have ok (t) (u) (hu : u ∈ supp (f t)) (v) (hv : v ∈ supp (f t)) :
        Wall.Allowed L (m+1) (fun C => C ⊆ A) u v :=
      ⟨pair_of_mem _ hu hv,s t _ hu,s t _ hv⟩
    obtain ⟨y,U,cU,e0,e1⟩ := Simplex.enlarge cf ok (fun _ _ h => h.1)
      (Wall.ideal_fills L m A ha) hk
    exact ⟨y,U,cU,e0,e1,fun _ => Set.mem_univ _⟩

/-- Cubical connectivity in Proposition 3 via finite induced subgraphs. -/
theorem cube_fills {H V : Type} [Group H] (L : GraphAction H V) (m : ℕ) :
    Fills m (Set.univ : Set (Realization (Faces L m))) Set.univ :=
  Cubes.from_finite_graphs L m fun K => finite_cube_fills K m

end
end Schesler.Short
