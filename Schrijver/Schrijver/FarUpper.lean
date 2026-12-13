import Schrijver.ProperBudget

/-! # An unconditional upper bound outside a narrow range of degree sequences -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Scalar Loop
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Except on a near-complete graph, a logarithmic bound applying at every degree
without an estimate on the number of regular tournaments above order nineteen. -/
theorem far_upper (he : EvenDegrees G) (hc : G.Preconnected) (ht : G ≠ ⊤)
    (hs : ∀ d, ¬NearComplete G d) : log (epsilon G) < ∑ i, clippedLog (deg G i) := by
  have hh := far_slack he hc (mt (clique_iff_top hc).mp ht) (hybrid_above he) hybrid_low hs
  rw [slack,budget_univ] at hh
  rw [log_formula he]
  refine lt_of_lt_of_eq (add_lt_add_left (sub_pos.mp hh) _) ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hybrid,clippedLog,scale_log]
  split
  · rw [price]
    ring
  · rw [potential,Profile.h_val (he i)]
    ring

theorem far_sharp (he : EvenDegrees G) (hc : G.Preconnected) (hs : ∀ d, ¬NearComplete G d)
    (hl : ∀ i, 20 ≤ deg G i → Enough (deg G i)) : Sharp G := by
  by_cases hn : CliqueComponents G
  · exact sharp_of_cliques he hn
  have hp : Above G price := by
    intro i
    apply price_above (he i)
    by_cases ht : 20 ≤ deg G i
    · exact hl i ht
    obtain ⟨m,hm⟩ := he i
    exact enough_upto18 (he i) (by omega)
  exact sharp_of_strict he hn (far_slack he hc hn hp (fun _ _ => rfl) hs)

theorem far_even_order (hc : Even (Fintype.card V)) (d : ℕ) : ¬NearComplete G d := by
  intro h
  obtain ⟨a,ha⟩ := h.even
  obtain ⟨b,hb⟩ := hc
  have := h.order
  omega

theorem far_no_universal (hs : ∀ i, deg G i+1 < Fintype.card V) (d : ℕ) : ¬NearComplete G d := by
  intro h
  obtain ⟨i,hi⟩ := h.universal
  exact (hs i).ne (by rw [hi,h.order])

/-- Two sufficient conditions left by the reduction, isolated from all the
graphs already treated without an angular comparison. -/
theorem reduction_sharp
    (hl : ∀ d, 20 ≤ d → Even d → Enough d)
    (hne : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (d : ℕ),
      H.Preconnected → EvenDegrees H → NearComplete H d → Sharp H)
    (he : EvenDegrees G) : Sharp G := by
  refine by_components (fun _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial) ?_ he trivial
  intro W _ H hc hh _
  by_cases h : ∃ d, NearComplete H d
  · obtain ⟨d,hd⟩ := h
    exact hne W H d hc hh hd
  · exact far_sharp hh hc (fun d hd => h ⟨d,hd⟩) (fun i hi => hl _ hi (hh i))

end Schrijver
