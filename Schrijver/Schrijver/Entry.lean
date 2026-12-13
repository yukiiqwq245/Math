import Schrijver.RowAngle

/-! # Endpoint estimates for one or two new entries of a row -/
noncomputable section
namespace Schrijver.Angle
open Real Finset
open scoped Classical

open Scalar


/-- The cost after the first deletion, allocated to one open neighbour.
The number of full neighbours is d-1-j. -/
def entry (d j : ℕ) (x b : ℝ) :=
  lastPrice d + j*b + ((d:ℝ)-1-j)*beta (d-2) + log (H d) - edgeMoment x j

theorem entry_bound {d j t : ℕ} {x b : ℝ}
    (h : RowTerm d x b) (hd : 2 ≤ d) (he : j+t+1 = d) :
    t*(beta (d-2) - smallR d) - (log (H (d-t))-log (H d)) ≤ entry d j x b := by
  have hi : (j:ℝ)+t+1 = d := by exact_mod_cast he
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm : Open.G x ≤ lastPrice d + j*b + t*smallR d := by
    have h1 := mul_le_mul_of_nonneg_left h.first (Nat.cast_nonneg (α:=ℝ) j)
    have h2 := mul_le_mul_of_nonneg_left h.second (Nat.cast_nonneg (α:=ℝ) t)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < d-1 by linarith)
    linear_combination h1 + h2 + (lastPrice d - Open.G x)*hi
  rw [show d-t = j+1 by omega,entry,show (d:ℝ)-1-j = t by linarith]
  linarith only [edge_bound h.lower h.upper j,hm]

theorem edge_two {d : ℕ} (hd : 4 ≤ d) :
    log (H (d-2)) - log (H d) = log ((d:ℝ)/(d-1:ℝ)) := by
  have hp : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 := H_step (d-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ d), Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat,
    show (d:ℝ)-2+1 = d-1 by ring,sub_add_cancel] at h1
  rw [h1,log_mul (by exact (div_pos (by linarith) (by linarith)).ne') (H_pos _).ne',
    log_div (by linarith : (d:ℝ)-1 ≠ 0) (by linarith),log_div (by linarith) (by linarith)]
  ring

theorem edge_one {d : ℕ} (hd : 4 ≤ d) :
    log (H (d-1)) - log (H d) ≤ log ((d:ℝ)/(d-1:ℝ))/2 := by
  have hc := H_convex (d-2)
  rw [show d-2+1=d-1 by omega,Nat.sub_add_cancel (by omega : 2 ≤ d)] at hc
  linarith only [hc,edge_two hd]

theorem one_gain {d j : ℕ} {x b : ℝ}
    (h : RowTerm d x b) (hd : 4 ≤ d) (he : Even d) (hj : j+1+1 = d) :
    (alpha d - gap d)/2 < entry d j x b := by
  have hb := entry_bound h (by omega) hj
  rw [Nat.cast_one] at hb
  linarith only [hb,edge_one hd,Deletion.second_gain hd (tests hd he)]

theorem two_gain {d j : ℕ} {x b : ℝ}
    (h : RowTerm d x b) (hd : 4 ≤ d) (he : Even d) (hj : j+2+1 = d) :
    alpha d - gap d < entry d j x b := by
  have hb := entry_bound h (by omega) hj
  rw [Nat.cast_ofNat] at hb
  linarith only [hb,edge_two hd,Deletion.second_gain hd (tests hd he)]

end Schrijver.Angle
