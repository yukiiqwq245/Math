import Schrijver.Angles
import Schrijver.OpenLog

/-! # Wallis bounds for integer exponents

The simple product identity controls the normalization at infinity.
All conclusions are proved using finite comparisons.
-/
noncomputable section
namespace Schrijver.Wallis
open Real Angle

def C := log (π/2) / 2
def chi (n : ℕ) : ℝ := log (H n) + C + log n/2
def err (n : ℕ) := chi n + 1/(4*(n:ℝ))

theorem H_antitone : Antitone H := by
  intro a b h
  exact div_le_div_of_nonneg_right (integral_sin_pow_antitone h) pi_pos.le

theorem product (n : ℕ) :
    H n * H (n+1) = 2/(π*((n:ℝ)+1)) := by
  induction n with
  | zero => simp [H_one]
  | succ n ih =>
    rw [H_step n,mul_left_comm (H (n+1)),mul_comm (H (n+1)),ih]
    push_cast
    have := pi_pos
    field_simp
    ring

theorem log_product (n : ℕ) :
    log (H n) + log (H (n+1)) = -2*C-log ((n:ℝ)+1) := by
  rw [← log_mul (H_pos _).ne' (H_pos _).ne',product,C,log_div (by norm_num) (by positivity),
    log_mul pi_pos.ne' (by positivity),log_div pi_pos.ne' (by norm_num)]
  ring

theorem rough {n : ℕ} (hn : 1 ≤ n) : -(1/(2*(n:ℝ))) ≤ chi n ∧ chi n ≤ 0 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_product n
  have hm := log_le_log (H_pos _) (H_antitone (Nat.le_succ n))
  have hh := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [log_div (by positivity) hn0.ne',div_sub_one hn0.ne',
    show (n:ℝ)+1-n = 1 by ring] at hh
  constructor
  · rw [chi,show (1:ℝ)/(2*n) = (1/n)/2 by ring]
    linarith
  · have hu := log_product (n-1)
    rw [Nat.sub_add_cancel hn,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at hu
    have h := log_le_log (H_pos _) (H_antitone (Nat.sub_le n 1))
    unfold chi
    linarith

theorem increment {n : ℕ} (hn : 1 ≤ n) :
    chi (n+2)-chi n = log (1+1/((n:ℝ)*(n+2)))/2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : 1+1/((n:ℝ)*(n+2)) = ((n:ℝ)+1)^2/(n*((n:ℝ)+2)) := by
    field_simp
    ring
  rw [chi,chi,H_step,log_mul (by positivity) (H_pos _).ne',
    log_div (by positivity) (by positivity),he,log_div (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity)]
  push_cast
  ring

theorem error_bounds {n : ℕ} (hn : 1 ≤ n) :
    -(1/(2*(n:ℝ))) ≤ err n ∧ err n ≤ 1/(2*(n:ℝ)) := by
  have h := rough hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : 0 < 1/(4*(n:ℝ)) := by positivity
  rw [err, show (1:ℝ)/(2*n)=2*(1/(4*n)) by ring]
  rw [show (1:ℝ)/(2*n)=2*(1/(4*n)) by ring] at h
  constructor <;> linarith

theorem error_step {n : ℕ} (hn : 1 ≤ n) :
    err (n+2) ≤ err n ∧
    err n - err (n+2) ≤ 1/(24*(n:ℝ)^3) - 1/(24*((n:ℝ)+2)^3) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let y := 1/((n:ℝ)*(n+2))
  have hy : 0 < y := by unfold y; positivity
  have h1 : err n-err (n+2) = (y-log (1+y))/2 := by
    have hh : chi (n+2)-chi n = log (1+y)/2 := increment hn
    rw [err,err,show chi (n+2) = chi n+log (1+y)/2 by linarith only [hh]]
    push_cast
    unfold y
    field_simp
    ring
  have h2 := log_le_sub_one_of_pos (by positivity : 0 < 1+y)
  have h3 := LogBounds.lower (by linarith : 1 ≤ 1+y)
  have h4 : y-y^2/2 ≤ log (1+y) := by
    refine le_trans ?_ h3
    field_simp
    nlinarith [pow_pos hy 3]
  constructor
  · linarith
  · have he : 1/(24*(n:ℝ)^3) - 1/(24*((n:ℝ)+2)^3) = y^2/4 + y^3/3 := by
      unfold y
      field_simp
      ring
    linarith [pow_pos hy 3]

end Schrijver.Wallis
