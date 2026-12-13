import Schrijver.Central

/-! # A coefficient estimate uniform in the degree

The degree is 2*m. After subtracting the constant and linear
terms in 1/d, the scaled remainders are nonnegative and decrease
when the degree increases. Only eleven coefficients are needed.
-/
noncomputable section
namespace Schrijver.Binomial
open Finset Real Scalar

def E (m j : ℕ) : ℝ :=
  (2*m:ℝ) * ((2*m:ℝ) * (c (m-j)/c m-1) - j)

@[simp] theorem E_zero (m : ℕ) : E m 0 = 0 := by
  simp [E, div_self (c_pos m).ne']

theorem den_pos {m j : ℕ} (h : j < m) :
    0 < 2*(m:ℝ)-2*j-1 := by
  have hp : (j:ℝ)+1 ≤ m := by exact_mod_cast h
  linarith

theorem E_step {m j : ℕ} (h : j < m) :
    E m (j+1) = E m j + ((2*m:ℝ)*(3*j+1)+E m j)/(2*m-2*j-1:ℝ) := by
  have he := c_step (m-(j+1))
  rw [show m-(j+1)+1 = m-j by omega, Nat.cast_sub h,Nat.cast_succ] at he
  have hp := den_pos h
  have hc := c_pos m
  rw [add_comm (E m j), ← sub_eq_iff_eq_add,eq_div_iff hp.ne']
  unfold E
  push_cast
  field_simp
  linear_combination -2*(m:ℝ)^2 * he

theorem E_nonneg {m j : ℕ} (h : j ≤ m) : 0 ≤ E m j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := den_pos h
    rw [E_step h]
    positivity

theorem E_decr {m n j : ℕ} (hm : j ≤ m) (hn : m ≤ n) : E n j ≤ E m j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := E_nonneg (show j ≤ m by omega)
    have h3 : (m:ℝ) ≤ n := by exact_mod_cast hn
    rw [E_step (hm.trans hn),E_step hm]
    refine add_le_add h1 ((div_le_div_iff₀ (den_pos (hm.trans hn)) (den_pos hm)).mpr ?_)
    have h4 : 0 ≤ (2*(j:ℝ)+1)*(3*j+1)+E m j := by positivity
    linarith only [mul_nonneg (sub_nonneg.mpr h3) h4,
      mul_nonneg (sub_nonneg.mpr h1) (den_pos hm).le]

theorem diagonal (j : ℕ) : c j * E j j ≤ 4*(j:ℝ)^2 := by
  have hp := c_pos j
  unfold E
  rw [Nat.sub_self,c_zero]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (j:ℝ)) hp.le]

def tail (n : ℕ) : ℝ := 8*((n:ℝ)^2+2*n+3)/2^n

theorem tail_step (n : ℕ) :
    tail n = 4*(n:ℝ)^2/2^n + tail (n+1) := by
  unfold tail
  rw [pow_succ]
  push_cast
  ring

theorem tail_pos (n : ℕ) : 0 < tail n := by
  unfold tail
  positivity

def mass (m j : ℕ) : ℝ := c j * E m j / 2^j

theorem mass_decr {m n j : ℕ} (hm : j ≤ m) (hn : m ≤ n) : mass n j ≤ mass m j :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (E_decr hm hn) (c_pos j).le) (by positivity)

theorem mass_last {m j : ℕ} (h : j ≤ m) :
    mass m j ≤ tail j - tail (j+1) := by
  rw [tail_step j,add_sub_cancel_right]
  exact (mass_decr le_rfl h).trans (div_le_div_of_nonneg_right (diagonal _) (by positivity))

theorem total_mass_decr (m : ℕ) :
    (∑ j ∈ range (m+1+1), mass (m+1) j) + tail (m+1+1) ≤
    (∑ j ∈ range (m+1), mass m j) + tail (m+1) := by
  rw [sum_range_succ,add_assoc]
  apply add_le_add
  · exact sum_le_sum fun j hj => mass_decr (Nat.le_of_lt_succ (mem_range.mp hj)) (by omega)
  · exact le_sub_iff_add_le.mp (mass_last le_rfl)

end Schrijver.Binomial
