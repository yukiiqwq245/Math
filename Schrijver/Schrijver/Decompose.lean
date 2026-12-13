import Schrijver.Kappa
import Schrijver.BaseTerm

/-! # An exact decomposition of the two leading terms -/
noncomputable section
namespace Schrijver.Profile
open Real Harmonic Scalar

def V (d : ℕ) : ℝ := log d/2 - d*alpha d

theorem A_identity {d : ℕ} (hp : 0 < (d:ℝ)) :
    d*alpha d = d*(openSum d + d*log (h d:ℝ) - (d+1:ℝ)*bar d) := by
  rw [alpha, beta, potential]
  field_simp
  ring

theorem B_identity (d : ℕ) : (d:ℝ)*beta d = -bar d-alpha d := by
  unfold alpha
  ring

theorem V_first {d : ℕ} (hp : 0 < (d:ℝ)) :
    V d = base d + log d/2 - d*(openSum d-log d/2+3/4) := by
  rw [V,A_identity hp,base]
  ring

theorem V_formula {D : ℕ} (hp : 0 < (D:ℝ)) :
    let y := 1/(D:ℝ)
    V (D+1) = (base (D+1)+1/(4*((D:ℝ)+1))) - corr D/2 - 1/3 +
      y*(H D/2+kappa D-J D-1/3) +
      y^2*(3*H D/2+kappa D-J D-1/24)+y^3*(H D/2-1/24) := by
  dsimp only
  rw [V_first (by positivity),T_formula hp,corr,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem J_bds {D : ℕ} (hd : 17 ≤ D) :
    5/4 < J D ∧ J D < 13/10 := by
  have hh := Q_bounds (by omega : 7 ≤ D)
  unfold J
  constructor <;> linarith

theorem center_bounds {D : ℕ} (hd : 17 ≤ D) (he : Even (D+1)) :
    7/8-(1/(D:ℝ))/3 < base (D+1)+1/(4*((D:ℝ)+1)) ∧
    base (D+1)+1/(4*((D:ℝ)+1)) < 7/8-23/100*(1/(D:ℝ)) := by
  obtain ⟨hl,hu⟩ := base_bounds (by omega : 18 ≤ D+1) he
  have hx : 17 ≤ (D:ℝ) := by exact_mod_cast hd
  have hp : 0 < (D:ℝ) := by linarith
  push_cast at hl hu
  constructor
  · refine lt_of_le_of_lt ?_ (add_lt_add_left hl (1/(4*((D:ℝ)+1))))
    field_simp
    linarith
  · refine lt_of_lt_of_le (add_lt_add_left hu (1/(4*((D:ℝ)+1)))) ?_
    field_simp
    linarith

theorem upper_x {D : ℕ} (hd : 17 ≤ D) : H D < log ((D:ℝ)+1)+578/1000 := by
  have h := (harmonic_bounds hd).2.1
  have hp : 0 < 1/(2*((D:ℝ)+1)) := by positivity
  rw [corr] at h
  linarith

theorem T_upper {D : ℕ} (hd : 17 ≤ D) :
    Scalar.openSum (D+1) ≤ log ((D:ℝ)+1)/2-3/4+
      (log ((D:ℝ)+1)/2+623/1000)/(D:ℝ) := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hh := (harmonic_bounds hd).2.2
  have hj := (J_bds hd).2
  have hk := lower_kappa hd
  rw [T_formula hp]
  have h1 : J D-H D-kappa D ≤ 0 := by linarith
  have h2 : 1/24-H D/2 ≤ 0 := by linarith
  have h3 : H D/2+1/3 ≤ log ((D:ℝ)+1)/2+623/1000 := by linarith [upper_x hd]
  rw [div_eq_mul_one_div (log ((D:ℝ)+1)/2+623/1000)]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg (1/(D:ℝ))),
    mul_nonpos_of_nonpos_of_nonneg h2 (by positivity : 0 ≤ (1/(D:ℝ))^3),
    mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1/(D:ℝ))]

end Schrijver.Profile
