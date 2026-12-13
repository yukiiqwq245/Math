import Schrijver.ChargeMargin

/-! # From one missing degree to the gain in the proxy -/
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


theorem positive_margin (hn : 21 ≤ N) (hl : 2*N ≤ 3*L)
    (he : E = 2 ∨ 4 ≤ E) (hc : 9*E ≤ 2*(N-1)) :
    27/100 + taxGap N/E ≤
      N/(N-E)*(log N-51/40-(N/(N-E)-1)/2 + 1/(4*N)-surcharge (N-E) E L) := by
  have hp : 0 < N := by linarith
  have hq : 14 ≤ L := by linarith
  have hr : 0 < L := by linarith
  have hd : 16 ≤ N-E := by linarith
  have hz : 0 < N-E := by linarith
  rcases he with he|he
  · subst E
    apply margin_two hn
    · field_simp; linarith
    · rw [div_le_div_iff₀ hz (by norm_num)]
      linarith
    · unfold surcharge
      apply le_trans (b:=(3/4+(2:ℝ)/(2*14))*(1+1/19)) _ (by norm_num)
      gcongr; linarith
  · have hd' : E/(2*L) ≤ 1/6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (tax_pos hn).le (by norm_num) he))
      (margin_many hn ?_ ?_ ?_)
    · rw [le_div_iff₀ hz]; linarith
    · rw [div_le_div_iff₀ hz (by norm_num)]; linarith
    · unfold surcharge
      apply le_trans (b:=(3/4+(1:ℝ)/6)*(1+1/16)) _ (by norm_num)
      gcongr

theorem bill_margin (hn : 21 ≤ N) (hl : 2*N ≤ 3*L)
    (he : E = 2 ∨ 4 ≤ E) (hc : 9*E ≤ 2*(N-1)) :
    bill N E L + (27/100*E + taxGap N)/N^2 ≤
      Profile.barFun (N-E) - Profile.barFun N := by
  have hp : 0 < N := by linarith
  have he' : 0 < E := by rcases he with h|h <;> linarith
  have hd : 0 < N-E := by linarith
  have hh := mul_le_mul_of_nonneg_left (positive_margin hn hl he hc)
    (show 0 ≤ E/N^2 by positivity)
  rw [← mul_assoc,show E/N^2*(N/(N-E)) = 1/(N-E)-1/N by field_simp;ring,
    show E/N^2*(27/100+taxGap N/E) = (27/100*E+taxGap N)/N^2 by field_simp] at hh
  rw [bill]
  linarith only [hh,price_slope hd (by linarith : N-E ≤ N)]

end Schrijver.Circular
