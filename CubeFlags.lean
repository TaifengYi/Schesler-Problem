/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import CubeAction

@[expose] public section


open Function Finset Metric SemidirectProduct
namespace Schesler.Wall
noncomputable section
open scoped Classical

variable {H V : Type} [Group H] (L : GraphAction H V) {m n : ℕ}
attribute [local instance high] cubeOrder

/-- Conjugate inclusion of the group of graph symmetries at the given vertex. -/
def atVertex (x : RAAG L) : H →* ProductGroup L where
  toFun h := ⟨x * (artinAction L h x)⁻¹,h⟩
  map_one' := SemidirectProduct.ext (by simp) rfl
  map_mul' h k := SemidirectProduct.ext (by
    simp [mul_assoc]) rfl

theorem atVertex_on (x z : RAAG L) (g : H) :
    onVertex L (atVertex L x g) (x * z) = x * artinAction L g z := by
  simp [onVertex,atVertex,mul_assoc]

theorem atVertex_eq {g : ProductGroup L} {x : RAAG L} (hx : onVertex L g x = x) :
    atVertex L x g.right = g :=
  SemidirectProduct.ext ((eq_mul_inv_iff_mul_eq.mpr hx).symm) rfl

theorem fixes_box {x : RAAG L} {u : Finset (V × Bool)}
    (hu : Compatible L u) (h : H) (hh : ∀ a ∈ u, L.act h a.1 = a.1)
    (y) (hy : y ∈ box L x u) : onVertex L (atVertex L x h) y = y := by
  obtain ⟨t,ht,rfl⟩ := (mem_box_iff L).mp hy
  have he : t.image (onDir L h) = t := by
    calc
      _ = t.image id := by
        apply image_congr
        intro a ha
        exact Prod.ext (hh a (ht ha)) rfl
      _ = _ := image_id
  rw [atVertex_on,word_act L h (hu.subset ht),he]

theorem fixes_directions {x : RAAG L} {u : Finset (V × Bool)} {g : ProductGroup L}
    (hg : ∀ y ∈ box L x u, onVertex L g y = y) :
    ∀ a ∈ u, L.act g.right a.1 = a.1 := by
  intro a ha
  have hx := atVertex_eq L (hg x (mem_box L x u))
  have he : x * word L {onDir L g.right a} = x * word L {a} := by
    have hy := hg (x * word L {a}) ((mem_box_iff L).mpr
      ⟨{a},singleton_subset_iff.mpr ha,rfl⟩)
    rw [←hx,atVertex_on,word_singleton,step_act] at hy
    rwa [word_singleton,word_singleton]
  have hd := word_inj L (by simp [Compatible]) (by simp [Compatible]) (mul_left_cancel he)
  exact congrArg Prod.fst (Finset.singleton_inj.mp hd)

theorem finite_index_of_cube {J : Type} [Group J]
    (s : FlagCell (Faces L m) n)
    (ι : J →* (cubeAction L m).fixCell (n:=n) s)
    (h : ∀ g : (cubeAction L m).fixCell (n:=n) s,
      (∀ y ∈ s.val (Fin.last n), onVertex L g.val y = y) → g ∈ ι.range) :
    ι.range.index ≠ 0 := by
  let T := (cubeAction L m).fixCell (n:=n) s
  let C := s.val (Fin.last n)
  have hc (g : T) : onBox L g.val C = C :=
    (carries_iff L g.val s s).mp g.property (Fin.last n)
  let f (g : T) (y : ↥C) : ↥C := ⟨onVertex L g.val y.val,by
    have hmem : onVertex L g.val y.val ∈ onBox L g.val C :=
      mem_image_of_mem _ y.property
    rwa [hc] at hmem⟩
  apply Subgroup.index_ne_zero_iff_finite.mpr
  apply Finite.of_injective (fun q : T ⧸ ι.range => f q.out)
  intro a b e
  rw [← Quotient.out_eq a,← Quotient.out_eq b]
  apply QuotientGroup.eq.mpr
  apply h
  intro y hy
  have e' : onVertex L a.out.val y = onVertex L b.out.val y :=
    congrArg Subtype.val (congrFun e ⟨y,hy⟩)
  change onVertex L (a.out.val⁻¹ * b.out.val) y = y
  rw [onVertex_mul,←e',←onVertex_mul,inv_mul_cancel,onVertex_one]

/-- A flag stabilizer is a finite extension of the conjugate pointwise
stabilizer of its largest cube's directions. The inclusion preserves the
projection to the acting group, hence also every pulled-back character. -/
theorem cube_fix_index (s : FlagCell (Faces L m) n) :
    ∃ p ≤ m, ∃ (a : Cliques L p)
      (ι : pointFix L ⊤ a.val →* (cubeAction L m).fixCell (n:=n) s),
      Injective ι ∧ ι.range.index ≠ 0 ∧ ∀ h, (ι h).val.right = h.val := by
  obtain ⟨x,u,hu,hsize,heq⟩ := (s.property (Fin.last n) (Fin.last n)).1
  obtain ⟨a,sg,ha⟩ := enumerate L hu
  let K := pointFix L ⊤ a.val
  let T := (cubeAction L m).fixCell (n:=n) s
  have ht (h : K) : atVertex L x h.val ∈ T := by
    have hh : ∀ d ∈ u, L.act h.val d.1 = d.1 := by
      rw [ha]
      intro d hd
      obtain ⟨i,_,rfl⟩ := mem_image.mp hd
      exact h.property.2 i
    apply (carries_iff L _ s s).mpr
    intro i
    have hsub := flag_subset L s (Fin.le_last i)
    rw [heq] at hsub
    calc
      onBox L _ (s.val i) = (s.val i).image id := by
        apply image_congr
        intro y hy
        exact fixes_box L hu h.val hh y (hsub hy)
      _ = _ := image_id
  let ι : K →* T := ((atVertex L x).comp K.subtype).codRestrict T ht
  refine ⟨u.card,hsize,a,ι,?_,?_,fun h => rfl⟩
  · intro b c e
    exact Subtype.ext (congrArg (fun k : T => k.val.right) e)
  · apply finite_index_of_cube L s
    intro g hg
    rw [heq] at hg
    have hdir := fixes_directions L hg
    have hr : g.val.right ∈ K := by
      refine ⟨Subgroup.mem_top _,fun i => ?_⟩
      rw [ha] at hdir
      exact hdir (a.val i,sg i) (mem_image_of_mem _ (mem_univ i))
    exact ⟨⟨g.val.right,hr⟩,Subtype.ext (atVertex_eq L (hg x (mem_box L x u)))⟩

theorem cube_fix_all (h : ∀ n, ∀ a : Fin n → V, AllF (pointFix L ⊤ a))
    (s : FlagCell (Faces L m) n) : AllF ((cubeAction L m).fixCell (n:=n) s) := by
  obtain ⟨p,_,a,ι,hi,hfi,_⟩ := cube_fix_index L s
  exact fun k => f_index _ _ ι hi hfi k (h p a.val k)

end
end Schesler.Wall
