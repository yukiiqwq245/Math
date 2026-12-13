import Schrijver.Margin

/-! # An explicit lower estimate for the complete graph on a short arc -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


omit [Fintype V] in
theorem log_comparison (S : Finset V) (hs : 21 ≤ S.card) :
    width (tilt S.card) / S.card * (scale S.card * exp (reserve S.card)) ≤
      normalizer S * exp (meanGain S.card (tilt S.card)) := by
  have h : 21 ≤ (S.card:ℝ) := by exact_mod_cast hs
  have hp : 0 < (S.card:ℝ) := by linarith
  have hm : 0 < tilt S.card := by unfold tilt; positivity
  have ht := width_pos hm
  have hn := Angle.H_pos (S.card+1)
  unfold normalizer scale
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (exp_pos _).ne' (exp_pos _).ne',
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp,log_exp,log_pow,
    log_div ht.ne' hp.ne',width_tilt hp,baseLog]
  linarith only [gain_margin h,
    mul_le_mul_of_nonneg_left (trial_term S.card (by omega)) hp.le]

theorem J_lower (hi : i ∈ S) (hs : 21 ≤ S.card) :
    scale S.card * exp (reserve S.card) ≤ J ⊤ S i := by
  have h : 21 ≤ (S.card:ℝ) := by exact_mod_cast hs
  have hp : 0 < (S.card:ℝ) := by linarith
  have hm : 0 < tilt S.card := by unfold tilt; positivity
  obtain ⟨ha,hb⟩ := tilt_bounds h
  have hd := integral_lower (S:=S) ha hb (mean_pos h).le (by omega)
  rw [add_sub_cancel_right,mul_one] at hd
  have hu := box_full (S:=S) ⊤ hm (by omega)
  rw [center_formula ⊤ hi hm] at hu
  exact le_of_mul_le_mul_left ((log_comparison S hs).trans (hd.trans hu))
    (div_pos (width_pos hm) hp)

end Schrijver.Circular
