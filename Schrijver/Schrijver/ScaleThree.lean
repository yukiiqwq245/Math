import Schrijver.ShortLower

/-! # The change of Gaussian scale after deleting three vertices -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {r q : ℝ}

theorem log_three (hr : 3 ≤ r) :
    ((r+1)/2) * (log (r+3)-log r) ≤ 3/2 := by
  have hp : 0 < r := by linarith
  let f := fun y : ℝ => (y-1/y)/2 - log y
  have hy : 1 ≤ (r+3)/r := (one_le_div hp).mpr (by linarith)
  have h := LogBounds.from_derivative (f:=f) hy (by
    intro y h
    have hu : 0 < y := by linarith [h.1]
    have hi := hasDerivAt_id' y
    refine ⟨_,((hi.sub ((hasDerivAt_const y (1:ℝ)).div hi hu.ne')).div_const 2).sub
      (hi.log hu.ne'),?_⟩
    norm_num
    field_simp
    nlinarith [sq_nonneg (y-1)])
  simp only [f,div_one,sub_self,zero_div,log_one,
    log_div (by positivity : r+3 ≠ 0) hp.ne'] at h
  have ha : 0 ≤ (r+1)/2 := by positivity
  refine (mul_le_mul_of_nonneg_left (sub_nonneg.mp h) ha).trans ?_
  field_simp
  nlinarith

theorem ratio_nine (hr : 3 ≤ r) (hq : 0 < q) (hs : q^2 ≤ r) :
    scale r ≤ (9*r^2/q) * scale (r+3) := by
  have hp : 0 < r := by linarith
  have ht : 3*Wallis.C + 3/2 < log 9 := by
    have hl := _root_.Schrijver.Bound.lt_log
      (by decide +kernel : (219:ℚ)/100 < (Box.automatic 9).lo)
    push_cast at hl
    linarith [Est.C_range.2]
  have hh := log_le_log (pow_pos hq 2) hs
  rw [log_pow,Nat.cast_ofNat] at hh
  rw [← log_le_log_iff (scale_pos _) (mul_pos (by positivity) (scale_pos _)),
    log_mul (by positivity) (scale_pos _).ne',log_div (by positivity) hq.ne',
    log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat,scale,scale,log_exp,log_exp,
    baseLog,baseLog]
  linarith only [ht,hh,log_three hr]

theorem H_square (hm : 1 ≤ m) : Angle.H m ^ 2 ≤ (2/π)/(m:ℝ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hm
  have hh := (Wallis.rough hm).2
  have ht := Angle.H_pos m
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,Nat.cast_ofNat,
    log_div (by positivity) hp.ne',log_div two_ne_zero pi_pos.ne']
  rw [Wallis.chi,Wallis.C,log_div pi_pos.ne' two_ne_zero] at hh
  linarith only [hh]

theorem density : 2/π ≤ 16/25 := by
  rw [div_le_iff₀ pi_pos]
  linarith [pi_gt_d2]

end Schrijver.Circular
