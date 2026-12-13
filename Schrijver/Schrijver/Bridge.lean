import Schrijver.GraphValues
import Schrijver.OpenVertex

/-! # Agreement of the open and full scalar definitions -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset

theorem arg_cast (d j : ℕ) : (g d j:ℝ) = Open.arg ((d:ℝ)-1) j := by
  rw [g,Open.arg_eq]
  push_cast
  rw [show (d:ℝ)-1+2-j = d+1-j by ring]

theorem prod_cast (d : ℕ) :
    (prod d:ℝ) = ∏ j ∈ range d, (1 - Open.arg ((d:ℝ)-1) j) := by
  have aux (n : ℕ) :
      ((((List.range n).map fun j => 1-g d j).prod:ℚ):ℝ) =
        ∏ j ∈ range n, (1 - Open.arg ((d:ℝ)-1) j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        Rat.cast_mul,Rat.cast_sub,Rat.cast_one,ih,arg_cast]
  exact aux d

theorem arg_below {D j : ℕ} (hj : j ≤ D) : Open.arg D j < 1 := by
  rcases j with _|j
  · simp [Open.arg]
  · apply Open.arg_lt _ (by exact_mod_cast hj)
    exact_mod_cast (by omega : 1 ≤ j+1)

theorem openSum_eq (D : ℕ) : openSum (D+1) = Open.tot D D := by
  rw [openSum,prod_cast,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    Real.log_prod (by
      intro j hj
      exact (sub_pos.mpr (arg_below (Nat.le_of_lt_succ (mem_range.mp hj)))).ne'),
    sum_range_succ',Open.tot]
  simp only [Nat.cast_zero,Open.arg,Nat.cast_add,Nat.cast_one,zero_mul,zero_div,sub_zero,
    log_one,add_zero,Open.row,Open.G]
  rw [← Finset.sum_neg_distrib]
  simp_rw [div_eq_mul_inv]
  rw [sum_mul]

theorem open_pot {D : ℕ} : Open.pot D D = openSum (D+1)/(D+1:ℝ) := by
  rw [Open.pot,openSum_eq]

theorem last_arg {D : ℕ} (h : 1 ≤ D) : Open.arg D D = z (D+1) := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast h
  rw [Open.arg_eq,z]
  push_cast
  rw [show (D:ℝ)+2-D = 2 by ring,add_sub_cancel_right]
  field_simp
  ring

theorem last_log {D : ℕ} (h : 1 ≤ D) :
    Open.G (Open.arg D D) = log (2*(D:ℝ)/(D+1))/2 := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast h
  rw [last_arg h,Open.G,z]
  push_cast
  rw [add_sub_cancel_right]
  have he : 1-((D:ℝ)+1-2)/(2*D) = (2*D/(D+1:ℝ))⁻¹ := by field_simp; ring
  rw [he,log_inv,neg_neg]

theorem r_step {D : ℕ} (h : 1 ≤ D) : Open.step D D = smallR (D+1) := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast h
  rw [← Open.diag D h,Open.excess,Open.avg_alt,Open.cost,← Open.arg,last_log h,
    open_pot,smallR]
  push_cast
  rw [add_sub_cancel_right]
  ring

theorem beta_pot (D : ℕ) :
    potential (D+1) - Open.pot D D = beta (D+1) := by
  rw [open_pot,beta,Nat.cast_add,Nat.cast_one]

end Schrijver.Scalar
