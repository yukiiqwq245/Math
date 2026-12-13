import Schrijver.PartialQ
import Schrijver.Universal

/-! # Summing the even price differences at a common scale -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle
variable {a d t : ℕ}

theorem minlog {x : ℝ} (hx : 8 ≤ x) : 1/2 < log x - 153/100 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 8) hx
  rw [show (8:ℝ) = 2^3 by norm_num, log_pow] at h
  push_cast at h
  linarith only [h,log_two_gt_d9]

theorem log_price_order {x y : ℝ} (hx : 8 ≤ x) (hy : x ≤ y) :
    x^2*(log y-153/100) ≤ y^2*(log x-153/100) := by
  have hp : 0 < x := by linarith
  have hl := (le_div_iff₀ hp).mp (Est.tangent (hp.trans_le hy) hp)
  have hu := mul_le_mul_of_nonneg_left (minlog hx).le
    (sub_nonneg.mpr (show x^2 ≤ y^2 by gcongr))
  linarith only [hu,mul_le_mul_of_nonneg_left hl hp.le,sq_nonneg (y-x)]

theorem unit_price (ha : 8 ≤ a) (he : Even a) (hd : a ≤ d) :
    2*(log d-153/100) ≤ (d:ℝ)^2*(potential (a-2)-potential a) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hl := log_price_order (by exact_mod_cast ha : 8 ≤ (a:ℝ))
    (by exact_mod_cast hd : (a:ℝ) ≤ d)
  have hu := (tests (by omega : 4 ≤ a) he).potential_gap
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hl,mul_le_mul_of_nonneg_left hu.le (sq_nonneg (d:ℝ))]

theorem total_price (ha : 6 ≤ a) (he : Even a) (hd : a ≤ d) (he' : Even d) :
    ((d:ℝ)-a)*(log d-153/100) ≤ (d:ℝ)^2*(potential a-potential d) := by
  suffices ht : ∀ b, a ≤ b → b ≤ d → Even b →
      ((b:ℝ)-a)*(log d-153/100) ≤ (d:ℝ)^2*(potential a-potential b) from
    ht d hd le_rfl he'
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hu he''
    by_cases hl : a = b
    · simp [hl]
    have hs : a ≤ b-2 ∧ 8 ≤ b := by
      obtain ⟨m,hm⟩ := he
      obtain ⟨j,hj⟩ := he''
      omega
    have ht := ih (b-2) (by omega) hs.1 (by omega) (prev_even (by omega : 4 ≤ b) he'').2
    rw [Nat.cast_sub (by omega : 2 ≤ b),Nat.cast_ofNat] at ht
    linarith only [ht,unit_price hs.2 he'' hu]

end Schrijver.Loop
