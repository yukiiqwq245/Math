import Schrijver.Entry

/-! # Integer interpolation for any two distinct rows with at least two new entries -/
noncomputable section
namespace Schrijver.Angle
open Real Finset
open scoped Classical

open Scalar


theorem entry_zero {d : ℕ} (hd : 4 ≤ d) (he : Even d) (x b : ℝ) :
    0 < entry d 0 x b := by
  have h := full_log hd he (by omega : 1 ≤ d-1) (by omega)
  rw [show d-(d-1)=1 by omega,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h
  have hn : 0 ≤ lastPrice d := Open.pot_nonneg le_rfl
  rw [entry,edge_zero,Nat.cast_zero]
  linarith only [h,hn]

theorem many_gain {d j t : ℕ} {x b : ℝ}
    (h : RowTerm d x b) (hd : 4 ≤ d) (he : Even d) (hj : j+t+1 = d) (ht : 2 ≤ t) :
    alpha d - t*gap d < entry d j x b := by
  let u := fun k : ℕ => alpha d - ((d:ℝ)-1-k)*gap d - entry d k x b
  have hc (k : ℕ) : 2*u (k+1) ≤ u k + u (k+2) := by
    unfold u entry
    push_cast
    linarith only [edge_convex h.lower k]
  have h0 : u 0 < 0 := by
    dsimp only [u]
    rw [Nat.cast_zero]
    linarith only [Deletion.spare hd (tests hd he),entry_zero hd he x b]
  have h1 : u (d-3) < 0 := by
    dsimp only [u]
    rw [Nat.cast_sub (by omega : 3 ≤ d),Nat.cast_ofNat]
    linarith only [two_gain h hd he (show d-3+2+1=d by omega),((tests hd he).nonneg hd).2]
  have h2 := between hc h0 h1 (Nat.zero_le j) (by omega)
  have h3 : (j:ℝ)+t+1 = d := by exact_mod_cast hj
  unfold u at h2
  rw [show (d:ℝ)-1-j=t by linarith only [h3]] at h2
  exact sub_neg.mp h2

end Schrijver.Angle
