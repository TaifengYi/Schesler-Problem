/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import RipsCarrier
public import RipsTemporal
public import RipsSubdivide

@[expose] public section


namespace Schesler.Rips
noncomputable section
variable {G R : Type} [Group G] [CommRing R] {M : Submonoid G} {m : ℕ}

/-- A controlled homotopy on each finite family of simplices gives
a uniform filling bound for all cycles. The mesh may depend on the family.
Only the displacement bound enters the resulting resolution. -/
theorem criterion_of_diagram
    (h : ∀ S : Set G, S.Finite → ∃ T : Set G, T.Finite ∧ Diagram M S T m) :
    Criterion M R m := by
  apply criterion_of_finite
  intro n hn S hs
  obtain ⟨T,ht,dg⟩ := h S hs
  let U := insert (1 : G) (S ∪ (T ∪ (fun p : G × G => p.1 * p.2) '' (T ×ˢ T)))
  have tu {a b : M} (h : Bounded M T a b) : Bounded M U a b := .inr (.inr (.inl h))
  refine ⟨U,(hs.union (ht.union ((ht.prod ht).image _))).insert 1,?_⟩
  intro I _ a c hc dc
  let E (i j : I) := Bounded M S (a i) (a j)
  obtain ⟨f,ε,b,he,hb,hf,h0⟩ := dg I a
  let g (x : I → ℝ) := f (0,x)
  obtain ⟨u,ue,hu⟩ := subdivide (I:=I) (R:=R) he n
  have close (l : List I) (hl : l.length = n) (sl : Small E l) :
      ∀ x, carrierSet a g l x → ∀ y, carrierSet a g l y → Bounded M U x y := by
    have p := h0 l (hl.le.trans hn) sl
    intro x hx y hy
    rcases hx with ⟨i,hi,rfl⟩|⟨z,hz,rfl⟩ <;> rcases hy with ⟨j,hj,rfl⟩|⟨w,hw,rfl⟩
    · exact .inr (.inl (sl i hi j hj))
    · exact tu (p _ hw i hi).1
    · exact tu (p _ hz j hj).2
    · have ne : l ≠ [] := by
        intro e
        have eq : z = 0 := funext fun i => by
          change z i = 0
          exact by_contra fun hi => by simpa [e] using hz.2.2 i hi
        simpa [eq] using hz.2.1
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l ne
      refine .inr (.inr (.inr ⟨((g z).val⁻¹ * (a i).val,(a i).val⁻¹ * (g w).val),
        ⟨(p _ hz i hi).2,(p _ hw i hi).1⟩,?_⟩))
      change (g z).val⁻¹ * (a i).val * ((a i).val⁻¹ * (g w).val) = _
      rw [mul_assoc,mul_inv_cancel_left]
  obtain ⟨v,hv,dv⟩ := carrier_cycle a g ue hu close c hc dc
  have closed : d (u c) = 0 := by
    have hd : d (u c) = u (d c) := by
      refine on_support (c:=c) (f:=d.comp u) (g:=u.comp d) ?_
      intro l hl
      rw [LinearMap.comp_apply,LinearMap.comp_apply,d_unit]
      exact (hu l (hc l hl).1.le).1
    rw [hd,dc,map_zero]
  have fine : Controlled (fun x y => x ∈ Region E m ∧ y ∈ Region E m ∧ dist x y < ε) n (u c) := by
    refine Holds.map hc u ?_
    intro l hl
    have sub : Face l ⊆ Region E m := fun _ hx => ⟨l,hl.1.le.trans hn,hl.2,hx⟩
    refine Holds.mono (hu l hl.1.le).2 fun t ht => ⟨ht.1.trans hl.1,?_⟩
    intro x hx y hy
    obtain ⟨ax,ay,xy⟩ := ht.2 x hx y hy
    exact ⟨sub ax,sub ay,xy⟩
  have bb : Bounded M U b b := .inl (inv_mul_cancel _)
  obtain ⟨w,hw,dw⟩ := temporal he hb (fun x hx y hy e => tu (hf x hx y hy e)) bb fine closed
  exact ⟨v+w,Holds.add hv hw,by rw [map_add,dv,dw]; exact sub_add_cancel _ _⟩
end
end Schesler.Rips
