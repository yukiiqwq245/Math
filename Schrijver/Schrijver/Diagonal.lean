import Schrijver.OpenSums

/-! # Lowering capacity and degree together

Comparison of adjacent rows after multiplying through by the
denominators of the averages. This includes the case of degree two.
-/

noncomputable section
namespace Schrijver.Open
open Finset Real

theorem diagonal_arg {D j m : ℝ} (hj : 1 ≤ j) (h : j ≤ m) (hd : m+1 ≤ D) :
    arg (D-1) j ≤ arg D (j+1) ∧
    (D-2)*(m+2)*arg (D-1) j ≤ D*m*arg D (j+1) := by
  have h0 : 0 < D := by linarith
  have hm : 0 < m := by linarith
  have hj0 : 0 < j := by linarith
  have hp : 0 < D-1 := by linarith
  have hq : 0 < D-1+2-j := by linarith
  rw [arg_eq,arg_eq,show D+2-(j+1) = D-1+2-j by ring,add_sub_cancel_right]
  constructor
  · field_simp
    rw [← sub_nonneg]
    obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
    obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp h
    obtain ⟨c,hc,rfl⟩ := le_iff_exists_nonneg_add.mp hj
    ring_nf
    positivity
  · field_simp
    rw [← sub_nonneg]
    obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
    obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp h
    obtain ⟨c,hc,rfl⟩ := le_iff_exists_nonneg_add.mp hj
    ring_nf
    positivity

theorem diagonal_row {D j m : ℝ} (hj : 1 ≤ j) (h : j ≤ m) (hd : m+1 ≤ D) :
    (D-2)*(m+2)*row (D-1) j ≤ D*m*row D (j+1) := by
  have h0 : 0 < D := by linarith
  have hm : 0 < m := by linarith
  have hj0 : 0 < j := by linarith
  have hq : 0 < D+2-(j+1) := by linarith
  have hx : 0 < arg D (j+1) := by rw [arg_eq,add_sub_cancel_right]; positivity
  have hu := arg_lt (by linarith : 1 ≤ j+1) (by linarith : j+1 ≤ D)
  have hy := arg_nn hj (by linarith : j ≤ D-1)
  obtain ⟨ha,hb⟩ := diagonal_arg hj h hd
  have hc := mul_le_mul_of_nonneg_left (chord hy ha hu)
    (show 0 ≤ (D-2)*(m+2) from mul_nonneg (by linarith) (by linarith))
  have he := mul_le_mul_of_nonneg_right hb (nn hx.le hu)
  rw [row,row]
  apply le_of_mul_le_mul_left _ hx
  linarith only [hc,he]

theorem shift_avg {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
    avg (D-1) m - avg D (m+1) ≤ 2/D * avg (D-1) m := by
  have hp : 0 < D := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hs : (D-2)*((m:ℝ)+2)*tot (D-1) m ≤ D*m*tot D (m+1) := by
    rw [tot,tot,sum_range_succ',Nat.cast_zero,zero_add,row_one,add_zero,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    push_cast
    exact diagonal_row (by simp) (by exact_mod_cast mem_range.mp hi) hd
  rw [avg,avg]
  push_cast
  rw [show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
  field_simp
  linarith only [hs]

end Schrijver.Open
