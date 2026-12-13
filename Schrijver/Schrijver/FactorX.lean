import Schrijver.XSums
import Schrijver.Bridge
import Mathlib.Algebra.BigOperators.Intervals

/-! # An exact factorization of the logarithmic open-vertex sum -/
noncomputable section
namespace Schrijver.Profile
open Real Finset Harmonic

def residual (u : ℝ) := log (1+u)-u+u^2/2
def remSum (D : ℕ) := ∑ j ∈ range D, residual (Xs D j)
def kappa (D : ℕ) := remSum D / (2*(1/(D:ℝ))^2)
def J (D : ℕ) := (7/2 + Q D) / 4

theorem reflected {D j : ℕ} (hj : j ∈ range D) :
    Open.row D ((↑(D-1-j:ℕ):ℝ)+1) =
      (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)- log (1+Xs D j))/2 := by
  have hv := mem_range.mp hj
  have h0 : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hn := (Xs_interval hj).1
  have hp : 0 < (j:ℝ)+1 := by positivity
  have he : 1-Open.arg D ((↑(D-1-j:ℕ):ℝ)+1) =
      (((j:ℝ)+1)/(j+1+1:ℝ))*(1+Xs D j) := by
    rw [Open.arg_eq, Nat.cast_sub (by omega : j ≤ D-1),
      Nat.cast_sub (by omega : 1 ≤ D),Nat.cast_one,
      show (D:ℝ)+2-(D-1-j+1) = (j:ℝ)+1+1 by ring]
    unfold Xs X
    field_simp
    ring
  rw [Open.row,Open.G,he,log_mul (by positivity) (by positivity),log_div hp.ne' (by positivity)]
  ring

theorem telescoping (D : ℕ) :
    (∑ j ∈ range D, (log ((j:ℝ)+1+1)-log ((j:ℝ)+1))) = log ((D:ℝ)+1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem factorization (D : ℕ) :
    Scalar.openSum (D+1) =
      (log ((D:ℝ)+1) - SX D + SQ D/2 - remSum D) / 2 := by
  rw [Scalar.openSum_eq,Open.tot,
    ← sum_range_reflect (fun j : ℕ => Open.row D (j+1)) D]
  have he : (∑ j ∈ range D, Open.row D ((↑(D-1-j:ℕ):ℝ)+1)) =
      ∑ j ∈ range D, (log ((j:ℝ)+1+1)-log ((j:ℝ)+1)-Xs D j+Xs D j^2*(1/2)
        -residual (Xs D j))*(1/2) := by
    apply sum_congr rfl
    intro j hj
    rw [reflected hj,residual]
    ring
  rw [he,← sum_mul,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,telescoping,← sum_mul]
  unfold SX SQ remSum
  ring

theorem T_formula {D : ℕ} (hp : 0 < (D:ℝ)) :
    let y : ℝ := 1/(D:ℝ)
    Scalar.openSum (D+1) = log ((D:ℝ)+1)/2-3/4+(H D/2+1/3)*y+
      (J D-H D-kappa D)*y^2+(1/24-H D/2)*y^3 := by
  dsimp only
  have h : remSum D = kappa D*(2*(1/(D:ℝ))^2) := by
    rw [kappa,div_mul_cancel₀ _ (by positivity)]
  rw [factorization,SX_eq hp,SQ_eq hp,h,J]
  ring

end Schrijver.Profile
