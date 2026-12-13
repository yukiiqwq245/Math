import Schrijver.Universal

/-! # Integer interpolation for a full neighbour of an open vertex -/
noncomputable section
namespace Schrijver.Angle
open Real Finset
open scoped Classical

open Scalar

theorem H_convex (k : ℕ) :
    2*log (H (k+1)) ≤ log (H k)+log (H (k+2)) := by
  have h := logconvex (plain_hyp continuous_sin (fun _ => le_rfl)) k
  simpa only [mom,one,one_mul,H] using h

theorem half_open {u : ℕ → ℝ} (hc : ∀ j, 2*u (j+1) ≤ u j+u (j+2))
    {a b i : ℕ} (ha : u a < 0) (hb : u b ≤ 0) (hl : a ≤ i) (hr : i < b) : u i < 0 := by
  have up : ∀ j, a ≤ j → 0 ≤ u j → u j < u (j+1) := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun h => (ha.not_ge h).elim
    | succ j _ ih =>
      intro h
      have h0 : u j < u (j+1) := by
        rcases lt_or_ge (u j) 0 with h1|h1
        · exact h1.trans_le h
        · exact ih h1
      linarith only [hc j,h0]
  by_contra! hp
  have h : ∀ j, i+1 ≤ j → 0 < u j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact hp.trans_lt (up i hl hp)
    | succ j h ih => exact ih.trans (up j (by omega) ih.le)
  exact hb.not_gt (h b hr)

theorem full_log {d n : ℕ} (hd : 4 ≤ d) (he : Even d) (hn : 1 ≤ n) (hu : n < d) :
    log (H (d-n)) - log (H d) < n*beta (d-2) := by
  let u := fun j : ℕ => log (H j)-log (H d)-((d:ℝ)-j)*beta (d-2)
  have hc (j : ℕ) : 2*u (j+1) ≤ u j+u (j+2) := by
    unfold u
    push_cast
    linarith only [H_convex j]
  have h1 : log (H 1) = -2 * (log (π/2)/2) := by
    rw [H_one,log_div (by norm_num) pi_pos.ne',log_div pi_pos.ne' (by norm_num)]
    ring
  have ha : u 1 < 0 := by
    dsimp only [u]
    rw [h1,Nat.cast_one,← _root_.Schrijver.Profile.h_val he]
    exact sub_neg.mpr (tests hd he).open_full
  have hh := half_open hc ha (show u d ≤ 0 by simp [u])
    (by omega : 1 ≤ d-n) (by omega)
  unfold u at hh
  rw [Nat.cast_sub hu.le,sub_sub_cancel] at hh
  exact sub_neg.mp hh

end Schrijver.Angle
