import Schrijver.CutNorm

/-! # The finite product inequality on crossing pairs -/
noncomputable section
namespace Schrijver.Closure
open Real Finset Port Network Cutset
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
  {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open Network


variable {E : Finset A} {f : V → Finset A → ℝ}

theorem network_CS (h : Paired p E) (hc : ∀ a ∈ E, g a ≠ g (p a))
    (hn : ∀ i X, 0 ≤ f i X) :
    (∑ D ∈ classes E p, ∏ i, f i (atRow g D i)) ≤
      ∏ i, √(∑ D ∈ (atRow g E i).powerset, f i D ^ 2) := by
  induction E using Finset.strongInductionOn generalizing f with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · have h0 : classes (∅ : Finset A) p = {∅} := by
        have hh : Stable p ∅ := fun _ => by simp
        simp [classes,hh]
      simp [h0,atRow,sqrt_sq (hn _ _)]
    have hs : rest p E a ⊂ E := by
      exact ⟨sdiff_subset,fun ht => (mem_sdiff.mp (ht ha)).2 (by simp [pair])⟩
    have h1 : ∀ i X, 0 ≤ shrink g p a f i X := by
      intro i X
      unfold shrink
      split
      · exact sqrt_nonneg _
      · exact hn _ _
    have h2 := ih _ hs (h.smaller a) (fun x hx => hc _ (hs.1 hx)) h1
    simp_rw [step_norm h ha (hc a ha)] at h2
    refine le_trans ?_ h2
    rw [← sum_filter_add_sum_filter_not (classes E p) (fun D => a ∈ D),add_comm,
      h.omit_class ha,h.with_class ha,← sum_add_distrib]
    exact sum_le_sum fun D _ => step_le (hc _ ha) hn D

end Schrijver.Closure
