import Schrijver.ShareScale

/-! # Comparing the two nonleading contributions in a single row -/
noncomputable section
namespace Schrijver.Open
open Real Finset
open scoped Classical

variable {D n j : ℝ}

def small (D j : ℝ) := j*(j-1)/(2*D^3)
def middle (D j : ℝ) := j*(j-1)*(j-2)/(2*D^3*(D+2-j))
def higher (D j : ℝ) := row D j - small D j

theorem higher_eq (hj : 1 ≤ j) (hd : j ≤ D) :
    higher D j = middle D j + remG (arg D j) := by
  have hp : 0 < D := by linarith
  have hq : 0 < D+2-j := by linarith
  rw [higher,middle,remG,small,row,arg_eq]
  field_simp
  ring

theorem shift_arg (hj : 2 ≤ j) (hd : j ≤ D) :
    arg (D-1) (j-1)*(1-1/D)^2 = (1-2/j)*arg D j := by
  have hp : 0 < D := by linarith
  have hp' : 0 < D-1 := by linarith
  have hj' : 0 < j := by linarith
  have hq : 0 < D+2-j := by linarith
  rw [arg_eq,arg_eq,show D-1+2-(j-1) = D+2-j by ring,one_sub_div hp.ne']
  field_simp
  ring

theorem shift_middle (hj : 2 ≤ j) (hd : j ≤ D) :
    middle (D-1) (j-1)*(1-1/D)^3 = (1-3/j)*middle D j := by
  have hp : 0 < D := by linarith
  have hp' : 0 < D-1 := by linarith
  have hj' : 0 < j := by linarith
  have hq : 0 < D+2-j := by linarith
  rw [middle,middle,show D-1+2-(j-1) = D+2-j by ring,one_sub_div hp.ne']
  field_simp
  ring

theorem shift_higher (hj : 2 ≤ j) (hs : j ≤ n) (hh : 3*n ≤ 2*D) :
    (n+1)*higher (D-1) (j-1) ≤ n*higher D j := by
  have ht : j ≤ D := by linarith
  have ht' : j-1 ≤ D-1 := by linarith
  have h1 : 1 ≤ j := by linarith
  have h2 : 1 ≤ j-1 := by linarith
  have hd : 1 ≤ D := by linarith
  have hn : 1 ≤ n := by linarith
  have hn' : 0 < n := by linarith
  have hp : 0 < 1-1/D := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < D)).mpr (by linarith))
  have hx := arg_nn h1 ht
  have hx' := arg_nn h2 ht'
  have hu := arg_lt h1 ht
  have hi : 0 ≤ middle D j := by
    have : 0 ≤ j-2 := by linarith
    have : 0 < j-1 := by linarith
    have : 0 < D+2-j := by linarith
    unfold middle
    positivity
  have hb : middle (D-1) (j-1) ≤ (1-1/n)*middle D j := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 3)
    rw [shift_middle hj ht,mul_right_comm _ (middle D j)]
    exact mul_le_mul_of_nonneg_right (third_order_row hd hn hh h1 hs) hi
  have ha : arg (D-1) (j-1) ≤ (1-1/(2*n))*arg D j := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    rw [shift_arg hj ht,mul_right_comm _ (arg D j)]
    exact mul_le_mul_of_nonneg_right (second_order_row hd hn hh h1 hs) hx
  have hr : 0 ≤ 1-1/(2*n) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hv := remG_bound hx hx' hu hr (sub_le_self _ (by positivity)) ha
  rw [higher_eq h1 ht,higher_eq h2 ht',mul_add,mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ n+1)).trans ?_)
    ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ n+1)).trans ?_)
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (margin_weights hn).1 hi
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (margin_weights hn).2 (remG_nn hx hu)

end Schrijver.Open
