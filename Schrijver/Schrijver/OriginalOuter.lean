import Schrijver.OuterRaw

/-! # The original 0.61 and 0.96 bounds with exact rational constants -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

/-- A secant bound used in the original two-deletion estimate.
Take the weighted sum of the tangent bounds at y, with weights
3(1-y) and 3y-2 for the two endpoints. -/
theorem log_chord {y : ℝ} (hy : 2/3 ≤ y) (hu : y ≤ 1) :
    -(61/50)*(1-y) ≤ log y := by
  have hp : 0 < y := by linarith
  have h3 := _root_.Schrijver.Bound.log_lt
    (by decide +kernel : (Box.automatic 3).hi < 1099/1000)
  push_cast at h3
  have h23 : -(61/150:ℝ) < log (2/3) := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith only [h3,log_two_gt_d9]
  have h1 := Est.support hp (by norm_num : (0:ℝ) < 2/3)
  have h2 := Est.support hp (by norm_num : (0:ℝ) < 1)
  rw [log_one,sub_zero] at h2
  have h0 : 0 ≤ 3*(1-y) := by linarith
  have hx : 0 ≤ 3*y-2 := by linarith
  have he : 3*(1-y)*((y-2/3)/y)+(3*y-2)*((y-1)/y) = 0 := by field_simp; ring
  linarith only [he,mul_le_mul_of_nonneg_left h1 h0,mul_le_mul_of_nonneg_left h2 hx,
    mul_le_mul_of_nonneg_left h23.le h0]

theorem original_loss {a : ℕ} (ha : 1 ≤ a) (hd : a ≤ d) (ht : 2*d ≤ 3*a) :
    (d:ℝ)*(log (H a)-log (H d)) ≤ 61*((d:ℝ)-a)/100 := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hu : (a:ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 < (d:ℝ) := hp.trans_le hu
  have hx : 2*(d:ℝ) ≤ 3*a := by exact_mod_cast ht
  have hh := chi_mono ha hd
  simp only [Wallis.chi] at hh
  have hm := log_chord (y:=(a:ℝ)/d) ((le_div_iff₀ hv).mpr (by linarith))
    ((div_le_one hv).mpr hu)
  rw [log_div hp.ne' hv.ne'] at hm
  have hy := mul_le_mul_of_nonneg_left hm hv.le
  rw [← mul_assoc,mul_comm (d:ℝ) _,mul_assoc,mul_sub (d:ℝ),mul_one,mul_div_cancel₀ _ hv.ne'] at hy
  linarith only [hy,mul_le_mul_of_nonneg_left hh hv.le]

theorem Stage.original_outer {t : ℕ} (h : Stage G S v d t) (he : EvenDegrees G)
    (hp : Above G p) (hd : 18 ≤ d) (ht : 3*t ≤ d) :
    t*(d*beta d+d*gap d-96/100) ≤ d*gain G p S v := by
  have hh := h.raw he hp (by omega)
  have h1 := original_loss (by omega : 1 ≤ d-t) (Nat.sub_le d t) (by omega)
  rw [Nat.cast_sub (by omega : t ≤ d),sub_sub_cancel] at h1
  have h2 := (Profile.r_bounds hd).2
  rw [gap]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d),
    h1,mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α:=ℝ) t)]

end Schrijver.Loop
