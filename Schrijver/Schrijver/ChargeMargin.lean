import Schrijver.PriceSlope

/-! # Uniform slack for every positive even deficit -/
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


def taxGap (N : ℝ) := (21/20)*(log N/2-1/4)

theorem log21 (hn : 21 ≤ N) : 76/25+(N-21)/N ≤ log N := by
  have hp : 0 < N := by linarith
  have hh := _root_.Schrijver.Bound.lt_log
    (by decide +kernel : (76:ℚ)/25 < (Box.automatic 21).lo)
  push_cast at hh
  linarith only [hh,Est.support hp (by norm_num : (0:ℝ) < 21)]

theorem log21_simple (hn : 21 ≤ N) : 76/25 ≤ log N := by
  have hp : 0 < N := by linarith
  exact le_trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hn) hp.le)) (log21 hn)

theorem tax_pos (hn : 21 ≤ N) : 0 < taxGap N := by
  unfold taxGap; linarith only [log21_simple hn]

theorem margin_two (hn : 21 ≤ N) (hu : 1+2/N ≤ u) (hv : u ≤ 21/19)
    (hc : w ≤ 173/200) :
    27/100 + taxGap N/2 ≤ u*(log N-51/40-(u-1)/2 + 1/(4*N)-w) := by
  have hp : 0 < N := by linarith
  have h1 : 1 ≤ u := by linarith [show 0 < 2/N by positivity]
  have h2 : (17/50:ℝ) ≤ log N-51/40-w-u/2 := by linarith only [hv,hc,log21_simple hn]
  have he : 27/100 + taxGap N/2 ≤ log N-51/40-173/200+17/50*(2/N)+1/(4*N) := by
    unfold taxGap
    have hh := log21 hn
    field_simp at hh ⊢
    linarith only [hh,hn]
  linarith only [he,hc,mul_le_mul (show 2/N ≤ u-1 by linarith only [hu]) h2
    (by norm_num) (by linarith),mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1/(4*N) by positivity)]

theorem margin_many (hn : 21 ≤ N) (hu : 1 ≤ u) (hv : u ≤ 9/7)
    (hc : w ≤ 49/50) :
    27/100 + taxGap N/4 ≤ u*(log N-51/40-(u-1)/2 + 1/(4*N)-w) := by
  have hp : 0 < N := by linarith
  have h2 : 0 ≤ log N-51/40-w-u/2 := by linarith only [hv,hc,log21_simple hn]
  unfold taxGap
  linarith only [log21_simple hn,hc,mul_nonneg (sub_nonneg.mpr hu) h2,
    mul_nonneg (by linarith only [hu] : 0 ≤ u) (show 0 ≤ 1/(4*N) by positivity)]

end Schrijver.Circular
