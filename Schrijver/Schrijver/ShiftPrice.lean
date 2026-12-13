import Schrijver.ShiftRow

/-! # A diagonal comparison throughout the two-thirds range -/
noncomputable section
namespace Schrijver.Open
open Real Finset
open scoped Classical

variable {D : ℝ} {n : ℕ}

theorem small_sum (D : ℝ) (n : ℕ) :
    (∑ j ∈ range n, small D (j+1)) =
      ((n:ℝ)+1)*n*(n-1)/(6*D^3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,small,Nat.cast_succ]
    ring

theorem partition (D : ℝ) (n : ℕ) :
    tot D n = ((n:ℝ)+1)*n*(n-1)/(6*D^3) +
      ∑ j ∈ range n, higher D (j+1) := by
  rw [← small_sum,← sum_add_distrib]
  simp [higher,tot]

theorem higher_sum (hh : 3*((n:ℝ)+1) ≤ 2*D) :
    ((n:ℝ)+2)*(∑ j ∈ range n, higher (D-1) (j+1)) ≤
      ((n:ℝ)+1)*(∑ j ∈ range (n+1), higher D (j+1)) := by
  rw [sum_range_succ',show higher D ((0:ℕ)+1) = 0 by simp [higher,small],add_zero,
    mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have he : (j:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hj
  have ht := shift_higher (by simp : (2:ℝ) ≤ j+2)
    (by linarith : (j:ℝ)+2 ≤ (n:ℝ)+1) hh
  rw [Nat.cast_succ,show (j:ℝ)+1+1 = j+2 by ring]
  rwa [show (n:ℝ)+1+1=n+2 by ring,show (j:ℝ)+2-1=j+1 by ring] at ht

theorem small_shift {n : ℝ} (hn : 1 ≤ n) (hd : 1 < D) (hh : 3*n ≤ 2*D) :
    (n-1)*(n-2)/(6*(D-1)^3) ≤ n*(n-1)/(6*D^3) := by
  have hp : 0 < D := by linarith
  have hp' := sub_pos.mpr hd
  have h0 := third_order hd.le hn hh
  have hm : 0 < n := by linarith
  rw [one_sub_div hm.ne',one_sub_div hp.ne',div_pow,div_le_div_iff₀ hm (by positivity)] at h0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hn1 := sub_nonneg.mpr hn
  linear_combination 6*(n-1) * h0

theorem pot_shift (hd : 1 < D) (hh : 3*((n:ℝ)+1) ≤ 2*D) :
    pot (D-1) n ≤ pot D (n+1) := by
  have h1 := higher_sum hh
  have h2 := small_shift (by simp : 1 ≤ (n:ℝ)+1) hd hh
  simp only [pot,partition,Nat.cast_succ,add_div]
  rw [show (n:ℝ)+1+1=n+2 by ring]
  refine add_le_add ?_ ?_
  · rw [show (n:ℝ)+1-1=n by ring,show (n:ℝ)+1-2=n-1 by ring] at h2
    have h3 : 0 < (n:ℝ)+1 := by positivity
    have h4 : 0 < (n:ℝ)+2 := by positivity
    rwa [show (n:ℝ)+1-1=n by ring,div_right_comm _ _ ((n:ℝ)+1),
      div_right_comm _ _ ((n:ℝ)+2),mul_assoc,mul_div_cancel_left₀ _ h3.ne',
      mul_assoc,mul_div_cancel_left₀ _ h4.ne']
  · rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((n:ℝ)+2),
      mul_comm _ ((n:ℝ)+1)]
    exact h1

end Schrijver.Open
