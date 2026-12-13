import Schrijver.Moments
import Schrijver.OpenVertex

/-! # Bounding the expectation by a finite binomial sum -/
noncomputable section
namespace Schrijver.Angle
open Binomial Real Finset

def kernel (d n : ℕ) (z t : ℝ) :=
  (sin t)^(d-n)*(√((sin t)^2+z*(cos t)^2))^n

def angular (d n : ℕ) (z : ℝ) := mean (kernel d n z)
def piece (d n j : ℕ) (z t : ℝ) :=
  (w n j*z^j)*(sin t^(d-2*j)*cos t^(2*j))

theorem kernel_cont (d n : ℕ) (z : ℝ) : Continuous (kernel d n z) := by
  unfold kernel
  fun_prop

theorem piece_cont (d n j : ℕ) (z : ℝ) : Continuous (piece d n j z) := by
  unfold piece
  fun_prop

theorem factor_kernel {d n : ℕ} {z t : ℝ} (hd : n ≤ d) (ht : t ∈ Set.Ioo 0 π) :
    kernel d n z t = sin t^d * (√(1+z*(cos t)^2/(sin t)^2))^n := by
  have hs := sin_pos_of_mem_Ioo ht
  have he : sin t^2+z*cos t^2 = sin t^2*(1+z*cos t^2/sin t^2) := by field_simp
  unfold kernel
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hs.le,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]

theorem piece_eq {d n j : ℕ} {z t : ℝ} (hd : 2*j ≤ d) (ht : t ∈ Set.Ioo 0 π) :
    sin t^d*(w n j*(z*(cos t)^2/(sin t)^2)^j) = piece d n j z t := by
  have hs := sin_pos_of_mem_Ioo ht
  unfold piece
  rw [div_pow,mul_pow,← pow_mul,← pow_mul,
    show sin t^d = sin t^(d-2*j)*sin t^(2*j) by rw [← pow_add,Nat.sub_add_cancel hd]]
  field_simp

theorem major_kernel {d n m : ℕ} (hn : 1 ≤ n) (hd : n < d) (ha : n ≤ 2*m)
    (hb : 2*m ≤ n+1) {z t : ℝ} (hz : 0 ≤ z) (ht : t ∈ Set.Ioo 0 π) :
    kernel d n z t ≤ ∑ j ∈ range (m+1), piece d n j z t := by
  have hs := sin_pos_of_mem_Ioo ht
  rw [factor_kernel hd.le ht]
  refine (mul_le_mul_of_nonneg_left
    (majorant hn ha hb (by positivity : 0 ≤ z*cos t^2/sin t^2)) (by positivity :
      0 ≤ sin t^d)).trans_eq ?_
  rw [T,mul_sum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  exact piece_eq (by omega) ht

theorem angular_le {d n m : ℕ} (hn : 1 ≤ n) (hd : n < d) (ha : n ≤ 2*m)
    (hb : 2*m ≤ n+1) {z : ℝ} (hz : 0 ≤ z) :
    angular d n z ≤ H d * S m (n*z/((d:ℝ)-1)) := by
  let s := range (m+1)
  let f := fun j : ℕ => piece d n j z
  have hc : ∀ j, Continuous (f j) := fun j => piece_cont _ _ _ _
  have hf : Continuous (fun t => ∑ j ∈ s, f j t) := continuous_finsetSum _ (fun j _ => hc j)
  refine (mean_mono (kernel_cont _ _ _) hf (fun _ ht => major_kernel hn hd ha hb hz ht)).trans ?_
  rw [mean_sum s f hc,S,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : j < m+1 := mem_range.mp hj
  have hm : 2*j ≤ n+1 := by omega
  change mean (fun t => (w n j*z^j)*(sin t^(d-2*j)*cos t^(2*j))) ≤ _
  rw [mean_mul]
  change w n j*z^j*mixed (d-2*j) j ≤ _
  rw [show (n:ℝ)*z/((d:ℝ)-1) = ((n:ℝ)/(d-1:ℝ))*z by ring,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (term_bound hn hd hm) (pow_nonneg hz j)]

theorem angular_pos {d n : ℕ} (hd : n ≤ d) {z : ℝ} (hz : 0 ≤ z) :
    0 < angular d n z := by
  refine (H_pos d).trans_le (mean_mono (by fun_prop) (kernel_cont _ _ _) ?_)
  intro t ht
  have hs := sin_pos_of_mem_Ioo ht
  rw [factor_kernel hd ht]
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_pow₀
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by simp; positivity)

end Schrijver.Angle
