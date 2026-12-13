import Schrijver.OpenDefs

/-! # Finite sums of logarithmic ordinates -/
noncomputable section
namespace Schrijver.Open
open Finset Real

theorem sum_quad (n : ℕ) :
    (∑ i ∈ range n, ((i:ℝ)+1)*i) = (n:ℝ)*(n+1)*(n-1)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem cmp_sum {D q x : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ) ≤ D)
    (hq : 0 < q) (hq' : q ≤ D+2-m) (hx : 0 < x) (hu : x < 1)
    (ha : arg D m ≤ x) :
    tot D m ≤ (m:ℝ)*(m+1)*(m-1)/3 * (G x/(D^2*q*x)) := by
  have h0 : 0 < D := by linarith
  rw [← sum_quad,sum_mul]
  apply sum_le_sum
  intro i hi
  have h1 : (i:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
  have h2 : (i:ℝ)+1 ≤ D := h1.trans hd
  have h3 : 1 ≤ (i:ℝ)+1 := by simp
  have hs := chord (arg_nn h3 h2) ((arg_inc h3 h1 hd).trans ha) hu
  have hb : arg D (i+1) ≤ ((i:ℝ)+1)*i/(D^2*q) := by
    rw [arg_eq,add_sub_cancel_right]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ hx
  refine hs.trans ((mul_le_mul_of_nonneg_right hb (nn hx.le hu)).trans (le_of_eq ?_))
  field_simp

theorem small_row {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
    tot D m ≤ ((m:ℝ)-1)*(D+2-(m+1))/(3*(D+2-(m+1)+1)) * row D (m+1) := by
  let q := D+2-((m:ℝ)+1)
  have h0 : 0 < D := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hq : 0 < q := by unfold q; linarith
  have h1 : 1 ≤ (m:ℝ)+1 := by simp
  have he : arg D (m+1) = ((m:ℝ)+1)*m/(D^2*q) := by rw [arg_eq,add_sub_cancel_right]
  have hx : 0 < arg D (m+1) := by rw [he]; positivity
  have hh := cmp_sum hm (by linarith : (m:ℝ) ≤ D) (by positivity : 0 < q+1)
    (by unfold q; linarith) hx (arg_lt h1 hd) (arg_inc hm (by linarith) hd)
  refine hh.trans_eq ?_
  change _ = ((m:ℝ)-1)*q/(3*(q+1)) * G (arg D (m+1))
  rw [he]
  field_simp

theorem large_row {D : ℝ} {m : ℕ} (hm : 1 ≤ (m:ℝ)) (hd : (m:ℝ)+1 ≤ D) :
    avg (D-1) m ≤ G (1/(D+2-(m+1)))*((m:ℝ)-1)/(3*(D-1)^2) := by
  let q := D+2-((m:ℝ)+1)
  have hq : 2 ≤ q := by unfold q; linarith
  have hq0 : 0 < q := by linarith
  have h0 : 0 < D-1 := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hm1 : (m:ℝ) ≤ D-1 := by linarith
  have hx : 1/q < 1 := (div_lt_one hq0).mpr (by linarith)
  have he : arg (D-1) m ≤ 1/q := by
    refine (scale_le hm hm1 (Z_nn hm hm1)).trans ?_
    rw [show q = (D-1)+2-m by unfold q; ring]
    exact Z_bound hm hm1
  have hh := cmp_sum hm hm1 hq0 (by unfold q; linarith)
    (by positivity : 0 < 1/q) hx he
  rw [avg]
  refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
  change _ = G (1/q)*((m:ℝ)-1)/(3*(D-1)^2)
  field_simp

end Schrijver.Open
