import Schrijver.ClosureBound
import Schrijver.OneAssignment

/-! # A full average over the two levels of boundary choices -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

def mixed (G : SimpleGraph V) (U R : Finset V) :=
  Closure.partialRows Prod.fst (Subdivision.boundary G R) (profile (Subdivision.boundary G U))

def saving (G : SimpleGraph V) (U R : Finset V) :=
  (1+decay^(mixed G U R).card)/2

theorem exterior_average (h : DenseBlock G S B W d) (hr : Division G (B ∪ W) R)
    (he : EvenDegrees G) (hc : G.Preconnected) (hz : cutSize G B W ≠ 0) :
    F G (B ∪ W ∪ R) ≤ F G R * (saving G (B ∪ W) R * allowance G B W d) := by
  let T := positions G (B ∪ W) R
  have h0 : (0:ℝ) < T.card := by exact_mod_cast hr.pos
  have h1 : (0:ℝ) < (systems G).card := by exact_mod_cast systems_pos he
  apply le_of_mul_le_mul_left _ h1
  rw [← mul_assoc (↑(systems G).card : ℝ) (F G R),show (systems G).card * F G R = total G R by
    rw [F,mul_div_cancel₀ _ h1.ne']]
  apply le_of_mul_le_mul_left _ h0
  rw [← nsmul_eq_mul,← sum_const,total,sum_mul,mul_sum]
  refine (sum_le_sum fun K hK => one_assignment h hr he hc hz hK).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have ha : 0 ≤ allowance G B W d := (exp_pos _).le
  have h2 : ∑ K ∈ T, factor (Stable (endPair G R m) K) ≤ T.card * saving G (B ∪ W) R :=
    Closure.factor_sum (end_pair hm R) Prod.fst (profile (Subdivision.boundary G (B ∪ W)))
  rw [← mul_sum,← sum_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 ha)
    (zero_le_one.trans (ways_ge G R m))).trans_eq (by ring)

end Schrijver.Cutset
