import Schrijver.RegularStep
import Schrijver.Prices
import Schrijver.DegreeTwo

/-! # Schrijver's conjecture and the explicit upper bound for regular graphs -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Scalar Loop
variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- A numerical upper bound for every connected noncomplete regular graph
of even degree at least four. No assumption on tournament counts is used. -/
theorem regular_noncomplete (hc : G.Preconnected) (ht : G ≠ ⊤)
    (hd : 4 ≤ d) (he : Even d) (hr : ∀ i, deg G i = d) :
    log (epsilon G) < Fintype.card V * ((↑(d/2:ℕ):ℝ)*log 2+bar d) := by
  have hv : EvenDegrees G := fun i => by rw [hr]; exact he
  have hh := regular_slack hc (mt (clique_iff_top hc).mp ht) hv hd hr
  simpa only [hr,sum_const,card_univ,nsmul_eq_mul] using proxy_bound hv hh

/-- At one given degree the only additional input is the complete-graph
probability estimate at that degree. -/
theorem sharp_regular_of_lower (he : Even d) (hr : ∀ i, deg G i = d)
    (hl : Enough d) : Sharp G := by
  have hv : EvenDegrees G := fun i => by rw [hr]; exact he
  by_cases hd : 4 ≤ d
  · refine by_components (fun _ _ H => ∀ i, deg H i = d) ?_ ?_ hv hr
    · intro W _ H s _ h hH i
      rw [h.deg_part,hH]
    · intro W _ H hc hh hH
      by_cases hn : CliqueComponents H
      · exact sharp_of_cliques hh hn
      have ha : Above H price := fun i => by rw [hH]; exact price_above he hl
      exact sharp_of_strict hh hn (strict_descent hh hn (regular_step hc hn hh ha hd hH))
  · obtain ⟨k,h⟩ := he
    exact sharp_degree_two hv fun i => by rw [hr]; omega

/-- Schrijver's bound and its equality criterion with arbitrary order. -/
theorem sharp_regular_low (he : Even d) (hr : ∀ i, deg G i = d) (hd : d ≤ 12) :
    Sharp G :=
  sharp_regular_of_lower he hr (enough_low hd)

end Schrijver
