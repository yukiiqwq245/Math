import Schrijver.TournamentLower
import Schrijver.Regular

/-! # Unrestricted even-degree inputs and the remaining comparison -/
noncomputable section
namespace Schrijver
open Real Finset
open scoped Classical

open Scalar Loop
variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

theorem regular_tournament_bound (he : Even d) : bar d ≤ logProb d :=
  Circular.enough_even he

theorem true_prices (he : EvenDegrees G) : Above G price :=
  fun i => price_above (he i) (Circular.enough_even (he i))

theorem prices_decrease (he : Even d) (hd : 20 ≤ d) : price d < price (d-2) :=
  previous_price hd he (Circular.enough_even (prev_even (by omega) he).2)

theorem sharp_regular (he : Even d) (hr : ∀ i, deg G i = d) : Sharp G :=
  sharp_regular_of_lower he hr (Circular.enough_even he)

theorem sharp_outside (he : EvenDegrees G) (hc : G.Preconnected)
    (hs : ∀ d, ¬NarrowCase G d) : Sharp G :=
  off_narrow he hc hs (fun i _ => Circular.enough_even (he i))

theorem sharp_even_order (he : EvenDegrees G) (hc : G.Preconnected)
    (hs : Even (Fintype.card V)) : Sharp G :=
  sharp_outside he hc fun d hn => far_even_order hs d hn.toNearComplete

theorem sharp_no_universal (he : EvenDegrees G) (hc : G.Preconnected)
    (hs : ∀ i, deg G i+1 < Fintype.card V) : Sharp G :=
  sharp_outside he hc fun d hn => far_no_universal hs d hn.toNearComplete

theorem only_narrow
    (hn : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (d : ℕ),
      H.Preconnected → EvenDegrees H → NarrowCase H d → (epsilon H : ℝ) < target H)
    (he : EvenDegrees G) : Sharp G :=
  strict_reduction Circular.enough_large hn he

end Schrijver
