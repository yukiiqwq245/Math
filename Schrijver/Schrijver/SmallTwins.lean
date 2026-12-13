import Schrijver.TwinCondition

/-! # Bounds under a true twin restriction -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Scalar Loop
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def clippedLog (d : ℕ) :=
  (↑(d/2:ℕ):ℝ)*log 2 + (if d ≤ 18 then logProb d else bar d)

/-- A strict upper bound with no hypothesis on tournament counts. -/
theorem small_twins_upper (he : EvenDegrees G) (hc : G.Preconnected) (ht : G ≠ ⊤)
    (hs : SmallTwinClasses G) : log (epsilon G) < ∑ i, clippedLog (deg G i) := by
  have hh := small_twins_slack he hc (mt (clique_iff_top hc).mp ht) hs
    (hybrid_above he) hybrid_low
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

/-- It suffices to prove the complete-graph lower bound at the
degrees above 18 which actually occur in the graph. -/
theorem sharp_small_twins (he : EvenDegrees G) (hs : SmallTwinClasses G)
    (hl : ∀ i, 20 ≤ deg G i → Enough (deg G i)) : Sharp G := by
  refine by_components (fun _ _ H => SmallTwinClasses H ∧
    ∀ i, 20 ≤ deg H i → Enough (deg H i)) ?_ ?_ he ⟨hs,hl⟩
  · intro W _ H s _ h hH
    refine ⟨hH.1.part h,fun i => ?_⟩
    rw [h.deg_part]
    exact hH.2 _
  · intro W _ H hc hh hH
    by_cases hn : CliqueComponents H
    · exact sharp_of_cliques hh hn
    have hp : Above H price := by
      intro i
      apply price_above (hh i)
      by_cases ht : 20 ≤ deg H i
      · exact hH.2 _ ht
      obtain ⟨m,hm⟩ := hh i
      exact enough_upto18 (hh i) (by omega)
    exact sharp_of_strict hh hn (small_twins_slack hh hc hn hH.1 hp (fun _ _ => rfl))

end Schrijver
