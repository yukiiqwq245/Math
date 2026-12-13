import Schrijver.CliquePrice

/-! # Price order from a lower bound only at the preceding even degree -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

theorem previous_price (hd : 20 ≤ d) (he : Even d) (hl : Enough (d-2)) :
    price d < price (d-2) :=
  (next_upper he hd).trans_le (price_above (prev_even (by omega) he).2 hl)

theorem price20 : price 20 < price 18 :=
  previous_price (by decide : 20 ≤ 20) (by decide) (enough_upto18 (by decide) (by decide))

def majorPrice (d : ℕ) := if d ≤ 18 then price d else max (price d) (potential d)

theorem major_small : ExactSmall majorPrice := fun _ hd => if_pos hd

theorem major_above (he : EvenDegrees G) : Above G majorPrice := by
  intro i
  rw [majorPrice]
  split
  · exact price_above (he i) (enough_upto18 (he i) ‹_›)
  · exact le_max_right _ _

theorem major_higher (d : ℕ) : price d ≤ majorPrice d := by
  unfold majorPrice
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem major_previous (hd : 20 ≤ d) (he : Even d) : price d < majorPrice (d-2) := by
  unfold majorPrice
  split
  · exact previous_price hd he (enough_upto18 (prev_even (by omega) he).2 ‹_›)
  exact (next_upper he hd).trans_le (le_max_right _ _)

theorem major_order (hd : 20 ≤ d) (he : Even d) : majorPrice d < majorPrice (d-2) := by
  have h0 := Profile.potential_diff hd he
  have h1 := (Exterior.range16 (by exact_mod_cast (by omega : 16 ≤ d) : 16 ≤ (d:ℝ))).1
  have h2 : potential d < potential (d-2) := sub_pos.mp
    (pos_of_mul_pos_right (by linarith only [h0,h1]) (by positivity : 0 ≤ (d:ℝ)^2/2))
  rw [majorPrice,if_neg (show ¬d ≤ 18 by omega)]
  apply max_lt (major_previous hd he)
  rw [majorPrice]
  split
  · exact h2.trans_le (price_above (prev_even (by omega) he).2
      (enough_upto18 (prev_even (by omega) he).2 ‹_›))
  exact h2.trans_le (le_max_right _ _)

end Schrijver.Loop
