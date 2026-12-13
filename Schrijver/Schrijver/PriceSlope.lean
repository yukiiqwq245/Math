import Schrijver.GlobalPrices
import Schrijver.IntegralComparison

/-! # Logarithmic slope of the tournament proxy -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Marginal
variable {k o : V} {a b t r : ℝ}


variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}

variable {N D E L : ℝ} {e : ℕ}

open Scalar


theorem half_log (h : 1 ≤ u) : log u ≤ (u-1/u)/2 := by
  let f := fun y : ℝ => (y-1/y)/2 - log y
  have hh := LogBounds.from_derivative (f:=f) h (by
    intro y hy
    have hp : 0 < y := by linarith [hy.1]
    have hi := hasDerivAt_id' y
    refine ⟨_,((hi.sub ((hasDerivAt_const y (1:ℝ)).div hi hp.ne')).div_const 2).sub
      (hi.log hp.ne'),?_⟩
    norm_num
    field_simp
    nlinarith [sq_nonneg (y-1)])
  simp only [f,div_one,sub_self,zero_div,log_one] at hh
  exact sub_nonneg.mp hh

theorem price_slope (hd : 0 < D) (hn : D ≤ N) :
    (log N - 51/40 - (N/D-1)/2 + 1/(4*N)) * (1/D-1/N) ≤
      Profile.barFun D - Profile.barFun N - (log N-log D)/2 := by
  have hp := hd.trans_le hn
  have hh := half_log ((one_le_div hd).mpr hn)
  rw [log_div hp.ne' hd.ne'] at hh
  have h1 : (log N - log D)/D ≤ (1+(N/D-1)/2) * (1/D-1/N) := by
    refine (div_le_div_of_nonneg_right hh hd.le).trans_eq ?_
    field_simp
    ring
  have h2 : 1/(4*N)*(1/D-1/N) ≤ 1/(8*D^2)-1/(8*N^2) := by
    field_simp
    nlinarith only [sq_nonneg (N-D)]
  have h3 := mul_le_mul_of_nonneg_right Est.C_range.1.le (sub_nonneg.mpr (one_div_le_one_div_of_le hd hn))
  rw [Profile.barFun,Profile.barFun]
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

end Schrijver.Circular
