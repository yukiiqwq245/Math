import Schrijver.FactorX
import Schrijver.Estimates

/-! # Upper and lower bounds on the summed remainder

A tangent and a secant of the cubic suffice. There is no numerical
quadrature, limiting constant or infinite series in this argument.
-/
noncomputable section
namespace Schrijver.Profile
open Real Finset Harmonic

theorem residual_low {x a : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2/15) (ha : 0 ≤ a) :
    (3/10)*(3*a^2*x-2*a^3) ≤ residual x := by
  have hc : 0 ≤ (x-a)^2*(x+2*a) := by positivity
  have hv := mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr hu)
  rw [residual]
  linarith only [hc,hv,Est.quartic hx]

theorem residual_high {x y t : ℝ} (hx : 0 ≤ x) (hu : x ≤ y*(2-t))
    (hy : 0 ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    residual x ≤ y^3/3*(8-7*t) := by
  have hc : (2-t)^3 ≤ 8-7*t := by
    linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
      (by linarith : 0 ≤ 5-t)]
  have ht3 := pow_le_pow_left₀ hx hu 3
  rw [mul_pow] at ht3
  rw [residual]
  linarith only [Est.cubic hx,ht3,mul_le_mul_of_nonneg_left hc (pow_nonneg hy 3)]

theorem SX_low {D : ℕ} (h : 17 ≤ D) : 5/4 ≤ SX D := by
  have hd : 17 ≤ (D:ℝ) := by exact_mod_cast h
  have hp : 0 < (D:ℝ) := by linarith
  have ht := (harmonic_bounds h).2.1
  rw [corr] at ht
  have hx := (Est.range18 (by linarith : 18 ≤ (D:ℝ)+1)).2
  have hf : 0 < 1/(2*((D:ℝ)+1)) := by positivity
  rw [SX_eq hp]
  field_simp
  linarith

theorem lower_kappa {D : ℕ} (h : 17 ≤ D) : 7/24 < kappa D := by
  let y := 1/(D:ℝ)
  let a := 5/4*y
  have hd : 17 ≤ (D:ℝ) := by exact_mod_cast h
  have hp : 0 < (D:ℝ) := by linarith
  have hy : 0 < y := by unfold y; positivity
  have ha : 0 < a := by unfold a; positivity
  have hv : y ≤ 1/15 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hh : (3/10)*(3*a^2*SX D-2*a^3*D) ≤ remSum D := by
    calc
      _ = ∑ j ∈ range D, (3/10)*(3*a^2*Xs D j-2*a^3) := by
        rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,SX]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have hu := Xs_interval hj
        apply residual_low hu.1 _ ha.le
        have hl : 0 ≤ ((j:ℝ)+1)*y := by positivity
        apply hu.2.trans
        change y*(2-((j:ℝ)+1)*y) ≤ _
        linarith only [hv,mul_nonneg hy.le hl]
  have hm := mul_le_mul_of_nonneg_left (SX_low h) (show 0 ≤ 3*a^2 by positivity)
  have he : a^3*(D:ℝ) = (5/4)^3*y^2 := by
    unfold a y
    field_simp
  rw [mul_assoc 2 (a^3),he] at hh
  change 7/24 < remSum D/(2*y^2)
  rw [lt_div_iff₀ (by positivity)]
  unfold a at hh hm
  linarith only [hh,hm,pow_pos hy 2]

theorem upper_kappa {D : ℕ} (h : 17 ≤ D) : kappa D ≤ 3/4 := by
  let y := 1/(D:ℝ)
  have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hy : 0 < y := by unfold y; positivity
  have hh : remSum D ≤ ∑ j ∈ range D, y^3/3*(8-7*((j:ℝ)+1)*y) := by
    apply sum_le_sum
    intro j hj
    rw [mul_assoc 7]
    obtain ⟨hl,hu⟩ := Xs_interval hj
    refine residual_high hl hu hy.le (by positivity) ?_
    rw [← div_eq_mul_one_div]
    exact (div_le_one hp).mpr (by exact_mod_cast mem_range.mp hj)
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib,linear_sum,
     sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
  change remSum D/(2*y^2) ≤ 3/4
  rw [div_le_iff₀ (by positivity)]
  apply hh.trans
  unfold y
  field_simp
  nlinarith

end Schrijver.Profile
