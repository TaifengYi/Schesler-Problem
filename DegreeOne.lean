/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import SigmaOne
public import LowLattice
public import FIndex
public import GraphNecessary

@[expose] public section


open Function Topology Topology.CWComplex Metric Set

namespace Schesler
noncomputable section
open GeometricOne Resolution

variable {G : Type} [Group G]

namespace GeometricOne

private def pairMap {Y : Type} (x y : Y) (a : Prism.Rim 1) := if a.val 0 = -1 then x else y

private theorem continuous_pairMap {Y : Type} [TopologicalSpace Y] (x y : Y) :
    Continuous (pairMap x y) :=
  (rim_paste (fun _ : Unit => x) (fun _ => y) continuous_const continuous_const).comp
    (continuous_const (y := ()) |>.prodMk continuous_id)

private theorem path_of_edge {X Y : Type} [TopologicalSpace Y] (x y : X) (i : X → Y)
    (hu : ∃ u : Prism.Disk 1 → Y, Continuous u ∧
      ∀ t : Prism.Rim 1, u (Prism.inc t) = i (pairMap x y t)) :
    Nonempty (Path (i x) (i y)) := by
  obtain ⟨u,cu,eu⟩ := hu
  let z : Prism.Disk 0 := ⟨0,mem_closedBall_self zero_le_one⟩
  let p (t : unitInterval) : Prism.Disk 1 := Prism.pack (z,t)
  have cp : Continuous p := Prism.continuous_pack.comp (continuous_const.prodMk continuous_id)
  let a := ep (-1) (by norm_num)
  let b := ep 1 (by norm_num)
  have e0 : p 0 = Prism.inc a := Subtype.ext (funext fun j => by
    rw [Subsingleton.elim j 0]
    change (2 : ℝ)*0-1 = -1
    ring)
  have e1 : p 1 = Prism.inc b := Subtype.ext (funext fun j => by
    rw [Subsingleton.elim j 0]
    change (2 : ℝ)*1-1 = 1
    ring)
  refine ⟨⟨⟨u ∘ p,cu.comp cp⟩,?_,?_⟩⟩
  · exact (congrArg u e0).trans ((eu a).trans (congrArg i (ite_eq_left rfl)))
  · exact (congrArg u e1).trans ((eu b).trans (congrArg i (ite_eq_right (show (1:ℝ) ≠ -1 by norm_num))))

attribute [local instance] Schesler.Stage.cw

/-- One edge per generator and one per vertex representative give enough
connections to make the zero stage path connected in the next stage. -/
theorem finite_edges [Group.FG G] (X : Stage G 1 0) : X.FiniteTest := by
  classical
  obtain ⟨S,hs,conn⟩ := cayley_of_fp_one G ℤ (fp_one_of_fg G ℤ)
  obtain ⟨A,fa,a,c,hc⟩ := orbitReps (X.few 0 (Nat.zero_le _))
  let _ := hs.fintype
  let v (j : A) := X.cw.map 0 (a j) 0
  let x := Classical.choice X.ne
  let finish : S ⊕ A → X.E := Sum.elim (fun s => X.r s.val x) v
  let f (i : S ⊕ A) : Prism.Rim 1 → X.E := pairMap x (finish i)
  refine ⟨S ⊕ A,inferInstance,f,fun _ => continuous_pairMap _ _,?_⟩
  intro Y i fill
  have edges (j) : Nonempty (Path (i.incl x) (i.incl (finish j))) :=
    path_of_edge x (finish j) i.incl (fill j)
  have shifts (g : G) (y : X.E) (h : Nonempty (Path (i.incl x) (i.incl y))) :
      Nonempty (Path (i.incl (X.r g x)) (i.incl (X.r g y))) := by
    rw [i.equiv,i.equiv]
    exact h.map (fun p => p.map (Y.cont g))
  have orbit (g : G) : Nonempty (Path (i.incl x) (i.incl (X.r g x))) := by
    apply conn (fun g => Nonempty (Path (i.incl x) (i.incl (X.r g x))))
    · rw [X.one]
      exact ⟨Path.refl _⟩
    intro b s h
    obtain ⟨q⟩ := shifts b (X.r s x) (edges (.inl ⟨s,h⟩))
    rw [X.mul]
    exact ⟨fun p => p.map (fun p => p.trans q),fun p => p.map (fun p => p.trans q.symm)⟩
  have all (y : X.E) : Nonempty (Path (i.incl x) (i.incl y)) := by
    have h : y ∈ (univ : Set X.E) := mem_univ _
    rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X.E))] at h
    obtain ⟨k,j,t,ht,rfl⟩ := mem_iUnion₂.mp h
    have hk : k = 0 := Nat.eq_zero_of_not_pos (fun h => (X.dim k h).false j)
    subst k
    obtain ⟨g,hg⟩ := hc j
    have ey : X.cw.map 0 j t = X.r g (v (c j)) := by
      rw [Subsingleton.elim t 0]
      exact (hg 0 (mem_closedBall_self zero_le_one)).symm
    change Nonempty (Path (i.incl x) (i.incl (X.cw.map 0 j t)))
    rw [ey]
    obtain ⟨p⟩ := orbit g
    obtain ⟨q⟩ := shifts g (v (c j)) (edges (.inr (c j)))
    exact ⟨p.trans q⟩
  apply fills_of_paths
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  obtain ⟨p⟩ := all u
  obtain ⟨q⟩ := all v
  exact ⟨p.symm.trans q,fun _ => mem_univ _⟩

end GeometricOne

/-- Finite generation is exactly the project’s CW condition in degree one. -/
theorem typeF_one_iff (G : Type) [Group G] : TypeF G 1 ↔ Group.FG G := by
  refine ⟨fun h => h.fg (Nat.zero_lt_succ _),fun h => Stage.typeF_of_finite_attach ?_⟩
  intro n hn X _
  have : n = 0 := Nat.lt_one_iff.mp hn
  subst n
  exact finite_edges X

/-- All nontrivial coefficient rings yield the same condition in degrees
zero and one, and this condition is geometric. -/
theorem low_typeF_iff_typeFP {m : ℕ} (hm : m ≤ 1) (G R : Type) [Group G]
    [CommRing R] [Nontrivial R] : TypeF G m ↔ TypeFP G R m := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h|h
  · subst m
    exact iff_of_true (typeF_zero G) (fp_zero G R)
  · subst m
    exact ⟨fun ht => ht.fp_one (Nat.zero_lt_succ _) R,
      fun hp => (typeF_one_iff G).mpr (fg_of_fp_one G R hp)⟩

/-- Geometric kernel criterion in degree one for integral epimorphisms. -/
theorem discrete_sigma_one (ht : TypeF G 1) (χ : G →* Multiplicative ℤ) (hs : Surjective χ) :
    TypeF χ.ker 1 ↔
      InSigma G (fun g => ((χ g).toAdd : ℝ)) 1 ∧ InSigma G (fun g => -((χ g).toAdd : ℝ)) 1 := by
  rw [low_typeF_iff_typeFP le_rfl _ ℤ,sigma_one_comparison ht _ ℤ,sigma_one_comparison ht _ ℤ]
  exact discrete_hom_sigma_one χ hs ℤ

/-- Both directions of the geometric graph-wreath criterion through degree one. -/
theorem graph_wreath_low {V : Type} (L : GraphAction G V)
    (fixAll : ∀ n, ∀ a : Fin n → V, AllF (pointFix L ⊤ a))
    {m : ℕ} (hm : m ≤ 1) : TypeF (ProductGroup L) m ↔ OrbitTest L ⊤ m := by
  refine ⟨fun h => orbitTest_of_typeFP L ((low_typeF_iff_typeFP hm _ ℤ).mp h),fun ho => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h|h
  · subst m
    exact typeF_zero _
  subst m
  let a : Fin 0 → V := Fin.elim0
  have hfg : Group.FG (pointFix L ⊤ a) := (typeF_one_iff _).mp (fixAll _ a 1)
  have : Group.FG G := Group.fg_of_surjective (f := (pointFix L ⊤ a).subtype)
    (fun g => ⟨⟨g,trivial,fun i => Fin.elim0 i⟩,rfl⟩)
  exact (typeF_one_iff _).mpr (productGroup_fg L ho)

/-- The dyadic interval groups in the Brown hypothesis satisfy F₁. -/
theorem DyadicAction.brown_one (p : ℕ) : TypeF (Fin (p+1) → DyadicAction.F) 1 := by
  have := DyadicAction.fg
  exact (typeF_one_iff _).mpr (by infer_instance)

namespace Circle

theorem lift_typeF_one : TypeF T 1 := (typeF_one_iff _).mpr T_fg

variable {d : ℕ}

theorem G_typeF_one (hd : 0 < d) : TypeF (Circle.G d) 1 := (typeF_one_iff _).mpr (G_fg hd)

/-- The geometric Sigma formula for the actual extension, in degree one. -/
theorem geometric_sigma_one (hd : 0 < d) (w : Fin d → ℝ) (hw : w ≠ 0) :
    InSigma (Circle.G d) (pull w) 1 ↔
      ∀ v : Vec d, Primitive v → weight v ≤ 1 → ¬ OnRay w v :=
  (sigma_one_comparison (G_typeF_one hd) (pull w) ℤ).trans (sigma_one hd ℤ w hw)

/-- All translation subgroups, including nonprimitive and lower-rank
lattices, satisfy the exact geometric test in degree one. -/
theorem lattice_typeF_one (hd : 0 < d) (D₀ : AddSubgroup (Vec d)) :
    TypeF (overG D₀) 1 ↔ Avoids D₀ 1 := by
  refine ⟨fun ht => by
    by_contra ha
    exact overG_not_fp D₀ _ ha ℤ (ht.fp_one (Nat.zero_lt_succ _) _),fun ha => ?_⟩
  obtain ⟨H,hi,hf⟩ := overG_finite_generation hd D₀ ha
  exact (typeF_finite_index H.subtype H.subtype_injective hi).mp ((typeF_one_iff _).mpr hf)

theorem geometric_kernel_one (hd : 0 < d) (v : Vec d) (hv : Primitive v) :
    TypeF (integral v).ker 1 ↔ 1 < weight v :=
  (typeF_one_iff _).trans (integral_fg hd v hv)

/-- The full degree-zero and degree-one instance of the manuscript's
formulas on the same group, with no unproved hypotheses. -/
theorem low_degrees_formula (hd : 0 < d) (m : ℕ) (hm : m ≤ 1) :
    TypeF (Circle.G d) m ∧
    (∀ v : Vec d, Primitive v → (TypeF (integral v).ker m ↔ m < weight v)) ∧
    ∀ (R : Type) [CommRing R] [Nontrivial R],
      (∀ D₀ : AddSubgroup (Vec d), (TypeF (overG D₀) m ↔ Avoids D₀ m) ∧
        (TypeFP (overG D₀) R m ↔ Avoids D₀ m)) ∧
      ∀ w : Fin d → ℝ, w ≠ 0 → (InSigma (Circle.G d) (pull w) m ↔ HomSigma (Circle.G d) R (pull w) m) ∧
        (HomSigma (Circle.G d) R (pull w) m ↔
          ∀ v : Vec d, Primitive v → weight v ≤ m → ¬ OnRay w v) := by
  refine ⟨(G_typeF_one hd).mono hm,?_,fun R _ _ => ⟨?_,?_⟩⟩
  · intro v hv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with e|e
    · subst m
      exact iff_of_true (typeF_zero _) (primitive_weight_pos hv)
    · subst m
      exact geometric_kernel_one hd _ hv
  · intro D₀
    have ht : TypeF (overG D₀) m ↔ Avoids D₀ m := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with e|e
      · subst m
        exact iff_of_true (typeF_zero _) (by
          by_contra h
          exact overG_not_fp D₀ 0 h R (fp_zero _ R))
      · subst m
        exact lattice_typeF_one hd D₀
    exact ⟨ht,(low_typeF_iff_typeFP hm _ R).symm.trans ht⟩
  · intro w hw
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with e|e
    · subst m
      have fp : HomSigma (Circle.G d) R (pull w) 0 := ⟨pull_real w hw,fp_zero _ _⟩
      exact ⟨iff_of_true ⟨pull_real w hw,Or.inl rfl⟩ fp,iff_of_true fp (pull_necessary R w 0 fp)⟩
    · subst m
      exact ⟨sigma_one_comparison (G_typeF_one hd) _ R,sigma_one hd R w hw⟩

end Circle
end
end Schesler
