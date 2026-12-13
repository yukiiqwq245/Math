import Schrijver.Remainder
import Schrijver.Endpoint

/-! # A single rational bound on the sum of all remainders -/
namespace Schrijver.Binomial
open Finset Real Scalar

theorem range_cast (n : ℕ) (f : ℕ → ℚ) :
    (((List.range n).map f).sum : ℚ) = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

def massQ (m j : ℕ) : ℚ :=
  h (2*j) * ((2*m:ℚ) * ((2*m:ℚ) * (h (2*(m-j))/h (2*m)-1) - j)) / 2^j

theorem mass_cast (m j : ℕ) : (massQ m j : ℝ) = mass m j := by
  simp only [massQ, mass, c, E]
  push_cast
  rfl

theorem small_mass :
    ((((List.range 12).map (massQ 11)).sum : ℚ) + 171/512) < 4 := by decide +kernel

theorem mass_eleven : (∑ j ∈ range (11+1), mass 11 j) + tail (11+1) < 4 := by
  have h := (Rat.cast_lt (K:=ℝ)).mpr small_mass
  rw [range_cast] at h
  push_cast at h
  simp only [mass_cast] at h
  rw [show tail (11+1) = 171/512 by norm_num [tail]]
  exact h

theorem four {m : ℕ} (hm : 11 ≤ m) :
    (∑ j ∈ range (m+1), mass m j) < 4 := by
  have h : (∑ j ∈ range (m+1), mass m j) + tail (m+1) < 4 := by
    induction m,hm using Nat.le_induction with
    | base => exact mass_eleven
    | succ m _ ih => exact (total_mass_decr m).trans_lt ih
  exact lt_trans (lt_add_of_pos_right _ (tail_pos _)) h

theorem polynomial (m : ℕ) (x : ℝ) (hx : x = z (2*m)) :
    (I (2*m) : ℝ) = ∑ j ∈ range (m+1), c j * (c (m-j)/c m) * x^j := by
  rw [I,Nat.mul_div_cancel_left m (by decide : 0 < 2),range_cast,hx]
  push_cast
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← Nat.mul_sub_left_distrib]
  unfold c
  ring

end Schrijver.Binomial
