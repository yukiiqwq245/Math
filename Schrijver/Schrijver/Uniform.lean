import Schrijver.Mass

/-! # The full-degree endpoint, with no asymptotic approximation

For every positive even degree from four on, the mixed ratio M
satisfies d log M < 7/12. No limit, Gaussian approximation or
infinite series is used.
-/
noncomputable section
namespace Schrijver.Binomial
open Finset Real Scalar

theorem mass_weight {m j : ℕ} (hj : j ≤ m) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    c j * E m j * x^j ≤ 2*x*mass m j := by
  have hm : 0 ≤ c j * E m j := mul_nonneg (c_pos _).le (E_nonneg hj)
  cases j with
  | zero => simp [mass]
  | succ j =>
    have he : (2*x)^(j+1) ≤ 2*x := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by linarith))
    rw [mul_pow] at he
    unfold mass
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he hm]

theorem scaled (m : ℕ) (x : ℝ) (hx : x = z (2*m)) :
    (2*m:ℝ)^2 * (I (2*m) : ℝ) =
    (2*m:ℝ)^2 * S m x + (2*m:ℝ) * J m x +
      ∑ j ∈ range (m+1), c j * E m j * x^j := by
  rw [polynomial m x hx, S,J,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold E
  ring

theorem root_cost {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    √(1-x)*(2*x*4) < 17/6 := by
  have hh : (√(1-x)*(2*x*4))^2 ≤ 8 := by
    rw [mul_pow,sq_sqrt (by linarith)]
    linarith only [mul_nonneg hx (sq_nonneg (1-2*x)), hu]
  nlinarith

theorem uniform (m : ℕ) (hm : 11 ≤ m) :
    ((2*m:ℕ):ℝ) * log (M (2*m)) < 7/12 := by
  let d : ℝ := 2*m
  let x : ℝ := z (2*m)
  have hd : 22 ≤ d := by unfold d; exact_mod_cast (by omega : 22 ≤ 2*m)
  have hd0 : 0 < d := by linarith
  have hx : x = (d-2)/(2*(d-1)) := by
    unfold x z d
    push_cast
    rfl
  have hk : 0 < 2*(d-1) := by linarith
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) hk.le
  have hx' : x ≤ 1/2 := by rw [hx,div_le_iff₀ hk]; linarith
  have hx1 : x < 1 := by linarith
  have hx2 : 0 < 1-x := by linarith
  have hratio : d*(x/(2*(1-x))) = d/2-1 := by
    have hh : x * (2*(d-1)) = d-2 := (div_eq_iff hk.ne').mp hx.symm |>.symm
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    linarith
  have he : (∑ j ∈ range (m+1), c j * E m j * x^j) ≤ 2*x*4 := by
    calc
      _ ≤ ∑ j ∈ range (m+1), 2*x*mass m j :=
        sum_le_sum fun j hj => mass_weight (Nat.le_of_lt_succ (mem_range.mp hj)) hx0 hx'
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (four hm).le (by positivity)
  have hi : 0 < (I (2*m) : ℝ) := by
    rw [polynomial m x rfl]
    apply sum_pos'
    · intro j _
      exact mul_nonneg (mul_nonneg (c_pos _).le (div_nonneg (c_pos _).le (c_pos _).le))
        (pow_nonneg hx0 _)
    · refine ⟨0,by simp,?_⟩
      simp [div_self (c_pos m).ne']
  have hv : M (2*m) = √(1-x)*(I (2*m) : ℝ) := rfl
  have hp : 0 < M (2*m) := by rw [hv]; positivity
  have hj : d^2 * M (2*m) < d^2 + (d/2 - 1) + 17/6 := by
    rw [hv, ← hratio]
    change (2*m:ℝ)^2 * (√(1-x)*(I (2*m) : ℝ)) < _
    rw [mul_left_comm,scaled m x rfl]
    have hS := mul_le_mul_of_nonneg_left (normalized m hx0 hx1) (sq_nonneg d)
    have hJ := mul_le_mul_of_nonneg_left (moment m hx0 hx1) hd0.le
    have hE := (mul_le_mul_of_nonneg_left he (sqrt_nonneg (1-x))).trans_lt (root_cost hx0 hx')
    unfold d at *
    linarith only [hS,hJ,hE]
  rw [show ((2*m:ℕ):ℝ) = d by unfold d; push_cast; rfl]
  apply lt_of_mul_lt_mul_left _ hd0.le
  linarith only [hj,hd,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (sq_nonneg d)]

end Schrijver.Binomial
namespace Schrijver.Scalar

theorem twenty : cross 20 := by decide +kernel

/-- The right-hand endpoint bound for every even degree in the proof. -/
theorem mixed_bound {d : ℕ} (hd : 4 ≤ d) (he : Even d) :
    (d:ℝ) * Real.log (M d) < 7/12 := by
  by_cases h1 : d ≤ 18
  · exact finite_cross ⟨hd,h1,he⟩
  by_cases h2 : d = 20
  · subst d
    exact cross_real (by decide) twenty
  obtain ⟨m,h⟩ := he
  rw [show d = 2*m by omega]
  exact Binomial.uniform m (by omega)

end Schrijver.Scalar
