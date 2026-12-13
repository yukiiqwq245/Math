import Schrijver.GapSum
import Schrijver.GapOpen

/-! # An affine bound for the harmonic correction -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar
variable {a d t : ℕ}

theorem savings_line (ht : 7 ≤ t) : 7*t/8-7/4 ≤ savings t := by
  induction t,ht using Nat.le_induction with
  | base =>
    rw [savings_harmonic]
    have h := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : (7:ℚ)*7/8-7/4 ≤ 7-harmonic 7)
    push_cast at h ⊢
    exact h
  | succ t ht ih =>
    have hv : 7/8 ≤ (t:ℝ)/(t+1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [show (7:ℝ) ≤ t by exact_mod_cast ht]
    rw [savings,sum_range_succ,← savings,Nat.cast_succ]
    linarith only [ih,hv]

def cc (d : ℝ) := d^2/(2*(d-1)^2*(d-3))
def linePhi (d y : ℝ) := log d-153/100 + cc d*(7*(d+1-y)/8-7/4)

theorem simple_corr (ht : 7 ≤ t) (ha : t ≤ a) (hu : a ≤ d-2) :
    ((d:ℝ)-a)*cc d*(7*t/8-7/4) ≤ (d:ℝ)^2*(corr d a*savings t) := by
  have hd : (9:ℝ) ≤ d := by exact_mod_cast (by omega : 9 ≤ d)
  have hh : (7:ℝ) ≤ t := by exact_mod_cast ht
  have hl : (t:ℝ) ≤ a := by exact_mod_cast ha
  have hb : (a:ℝ)+2 ≤ d := by exact_mod_cast (by omega : a+2 ≤ d)
  have he := savings_line ht
  have hv : 0 ≤ 7*(t:ℝ)/8-7/4 := by linarith
  have hp : 0 < (a:ℝ)-1 := by linarith
  have hw : 0 < (d:ℝ)-1 := by linarith
  have hx : 0 ≤ (d:ℝ)-a := by linarith
  rw [cc,show ((d:ℝ)-a) * (d^2/(2*(d-1)^2*(d-3))) =
    d^2 * (((d:ℝ)-a)/(2*(d-1)^2*(d-3))) by ring,mul_assoc,corr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul _ he hv (by positivity)
  apply div_le_div_of_nonneg_left hx (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith : (a:ℝ)-1 ≤ d-3) (by positivity)

theorem simple_Q (ht : 7 ≤ t) (ha : t ≤ a) (hu : a ≤ d-2) (he : Even a)
    (he' : Even d) (hh : 3*(d-t) ≤ 2*(d-1)) :
    ((d:ℝ)-a)*linePhi d ((d:ℝ)+1-t) ≤ (d:ℝ)^2*Q d t a := by
  have h1 := total_price (by omega : 6 ≤ a) he (by omega : a ≤ d) he'
  have h2 := mul_le_mul_of_nonneg_left (left_rises (d:=d) (by omega) ha (by omega) hh)
    (sq_nonneg (d:ℝ))
  rw [linePhi,show (d:ℝ)+1-(d+1-t)=t by ring,Q,recovered,recovered]
  linarith only [h1,h2,simple_corr ht ha hu]

end Schrijver.Loop
