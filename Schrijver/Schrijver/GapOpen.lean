import Schrijver.ShiftPrice
import Schrijver.PartialQ

/-! # Recovering the loss at smaller capacities -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle
variable {a d t : ℕ}

theorem left_rises (ht2 : 2 ≤ t) (ha : t ≤ a) (hd : a ≤ d)
    (hh : 3*(d-t) ≤ 2*(d-1)) : leftPrice a t ≤ leftPrice d t := by
  have ht : 1 ≤ t := by omega
  induction d,hd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    have hh' : 3*(d-t) ≤ 2*(d-1) := by omega
    refine (ih hh').trans ?_
    rw [left_open _ (by omega : 1 ≤ d) ht,left_open _ (by omega : 1 ≤ d+1) ht,
      Nat.add_sub_cancel,show d+1-t = d-t+1 by omega,Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one]
    have hd' : 1 < (d:ℝ) := by exact_mod_cast (by omega : 1 < d)
    apply Open.pot_shift hd'
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact_mod_cast (by omega : 3*(d-t+1) ≤ 2*d)

end Schrijver.Loop
