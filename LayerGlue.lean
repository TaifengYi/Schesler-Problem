/-
Copyright (c) 2026 Yi Taifeng. Released under the Apache License 2.0.
-/
module

public import ActionLayer

@[expose] public section


open Function Topology Topology.CWComplex Set Metric

namespace Schesler.Compress
noncomputable section
open Prism

variable {G E Y X : Type} [Group G] [TopologicalSpace E] [T2Space E] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace X]
    {d : CWComplex (univ : Set E)} {c : CWComplex (univ : Set Y)}
    {L : ChartAction G d} {A : ChartAction G c} {r : G → X → X} {k j n : ℕ}

/-- Paste the next family of product cells with equivariant overlap along
their vertical boundaries. -/
theorem glue {b : WeakProd d c → X} (hb : Layer L A r n j b) (he : k+j = n)
    (v : c.cell j → E → Disk j → X)
    (cv : ∀ s, ContinuousOn (fun z : E × Disk j => v s z.1 z.2) (sk d k ×ˢ univ))
    (ev : ∀ g (s t : c.cell j), (∀ x ∈ closedBall 0 1, A.run g (c.map j s x) = c.map j t x) →
      ∀ x ∈ sk d k, ∀ w, v t (L.run g x) w = r g (v s x w))
    (iv : ∀ s x, x ∈ sk d k → ∀ w, v s x (inc w) = boundary b s x w) :
    ∃ b' : WeakProd d c → X, Layer L A r n (j+1) b' ∧ EqOn b' b (region d c n j) ∧
      ∀ s x, x ∈ sk d k → ∀ w : Disk j, b' ⟨x,c.map j s w⟩ = v s x w := by
  have paste (x : E) : ∃ p : Y → X, (∀ y ∈ sk c j, p y = b ⟨x,y⟩) ∧
      (x ∈ sk d k → ∀ s : c.cell j, ∀ w : Disk j, p (c.map j s w) = v s x w) := by
    by_cases h : x ∈ sk d k
    · obtain ⟨p,hp,ep⟩ := paste_skeleton (cw:=c) (fun y => b ⟨x,y⟩) (fun s => v s x)
        (fun s => iv s x h)
      exact ⟨p,fun _ hy => hp hy,fun _ => ep⟩
    exact ⟨fun y => b ⟨x,y⟩, fun _ _ => rfl, fun hx => (h hx).elim⟩
  choose p hp ep using paste
  let b' (z : WeakProd d c) := p z.fst z.snd
  have hb' : EqOn b' b (region d c n j) := by
    rintro ⟨x,y⟩ ⟨l,hl,_,hy⟩
    exact hp x y (sk_le hl hy)
  have low (g : G) {z : WeakProd d c} (hz : z ∈ region d c n j) :
      b' (WeakProd.act L A g z) = r g (b' z) := by
    have hg : WeakProd.act L A g z ∈ region d c n j := by
      obtain ⟨l,hl,hx,hy⟩ := hz
      exact ⟨l,hl,sk_preserve L _ _ hx,sk_preserve A _ _ hy⟩
    rw [hb' hg,hb' hz,hb.2 g z hz]
  refine ⟨b',⟨?_,?_⟩,hb',fun s x hx w => ep x hx s w⟩
  · intro u l h hl i s
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with e|e
    · subst l
      have hc : Continuous (fun z : Disk u × Disk j => v s (d.map u i z.1) z.2) :=
        (cv s).comp_continuous (((d.continuousOn _ _).domRestrict.comp continuous_fst).prodMk
          continuous_snd) (fun z => ⟨chart_mem (d:=d) i z.1 (by omega),mem_univ _⟩)
      exact hc.congr fun z => (ep _ (chart_mem (d:=d) i z.1 (by omega)) s z.2).symm
    apply (hb.1 u l h e i s).congr
    intro z
    exact (hb' (low_region e (chart_mem (d:=d) i z.1 (by omega))
      (chart_mem (d:=c) s z.2 (Nat.lt_succ_self _)))).symm
  · rintro g ⟨x,y⟩ ⟨l,hl,hx,hy⟩
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with e|e
    · subst l
      change x ∈ sk d (n-j) at hx
      rw [show n-j = k by omega] at hx
      obtain ⟨m,hm,s,w,hw,rfl⟩ := CWComplex.mem_skeletonLT_iff.mp (show y ∈ sk c (j+1) from hy)
      rcases (Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hm)).eq_or_lt with e|e
      · subst m
        obtain ⟨t,ht⟩ := A.cellular g j s
        let q : Disk j := ⟨w,ball_subset_closedBall hw⟩
        change p (L.run g x) (A.run g (c.map j s q)) = r g (p x (c.map j s q))
        rw [ht _ q.property,ep _ (sk_preserve L g k hx) t q,ep _ hx s q,ev g s t ht x hx q]
      exact low g (low_region e (sk_le (by omega) hx)
        (chart_mem (d:=c) s ⟨w,ball_subset_closedBall hw⟩ (Nat.lt_succ_self _)))
    exact low g (low_region e hx hy)

end
end Schesler.Compress
