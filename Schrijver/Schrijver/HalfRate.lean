import Schrijver.Universal

/-! # A discrete angular inequality at the half parameter

Only ordinary derivatives in the angle are needed. In particular,
the exponent is never a differentiation variable.
-/
noncomputable section
namespace Schrijver.Angle
open Real

def rho (x : ℝ) := rad (1/2) x

theorem rho_sq (x : ℝ) : rho x ^ 2 = sin x ^ 2 + 1/2*cos x ^ 2 := sq_sqrt (by positivity)

theorem rho_pos (x : ℝ) : 0 < rho x := by
  apply sqrt_pos.mpr
  nlinarith [sin_sq_add_cos_sq x,sq_nonneg (sin x)]

theorem rho_cont : Continuous rho := rad_cont _

theorem rho_deriv (x : ℝ) : HasDerivAt rho (sin x*cos x/(2*rho x)) x := by
  have h : 0 < sin x^2+1/2*cos x^2 := by rw [← rho_sq]; exact pow_pos (rho_pos _) _
  have hv := (((hasDerivAt_sin x).pow 2).add
    (((hasDerivAt_cos x).pow 2).const_mul (1/2))).sqrt h.ne'
  convert! hv using 1
  unfold rho rad
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

def rate (t : ℕ) (x : ℝ) :=
  (cos x ^ 2 - sin x ^ 2)*rho x ^ t +
    (t:ℝ)*(sin x*cos x)^2*rho x ^ t/(2*rho x^2)

theorem rate_cont (t : ℕ) : Continuous (rate t) := by
  have h := rho_cont
  unfold rate
  fun_prop (disch:= intro x; have := rho_pos x; positivity)

theorem rate_integral (t : ℕ) : mean (rate t) = 0 := by
  let f := fun x => sin x*cos x*rho x^t
  have hh := rate_cont t
  have hv : ∀ x ∈ Set.uIcc 0 π, HasDerivAt f (rate t x) x := by
    intro x _
    have h := ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).mul ((rho_deriv x).pow t)
    unfold f rate
    convert! h using 1
    simp only [Pi.pow_apply,Pi.mul_apply]
    have hr := rho_pos x
    cases t with
    | zero => simp; ring
    | succ n =>
      rw [Nat.add_sub_cancel,pow_succ]
      field_simp
      ring
  rw [mean,intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hh.intervalIntegrable _ _)]
  simp [f]

theorem rate_bound (t : ℕ) (x : ℝ) :
    rate t x ≤ (2*((t:ℝ)+4))*(rho x ^ t - rho x ^ (t+1))-rho x^t := by
  have hp := rho_pos x
  have hr : (sin x*cos x)^2 ≤ rho x^2*cos x^2 := by
    rw [mul_pow,rho_sq]
    nlinarith [sq_nonneg (cos x^2)]
  have h1 : cos x^2 ≤ 4*(1-rho x) := by
    nlinarith [rho_sq x,sin_sq_add_cos_sq x,sq_nonneg (1-rho x)]
  have h2 : (t:ℝ)*(sin x*cos x)^2*rho x ^ t/(2*rho x^2) ≤
      (t:ℝ)/2*cos x^2*rho x^t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (t:ℝ)*rho x^t)]
  rw [rate,pow_succ (rho x) t]
  linarith only [h2,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2+(t:ℝ)/2)*rho x^t),
    congrArg (fun a => a*rho x^t) (sin_sq_add_cos_sq x)]

end Schrijver.Angle
