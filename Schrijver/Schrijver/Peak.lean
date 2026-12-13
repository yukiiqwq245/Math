import Schrijver.Levels

/-! # The maximizer when the two ordinary degrees coincide -/
noncomputable section
namespace Schrijver.Open

theorem peak {n D B : ℕ} (hn : 1 ≤ n) (hd : n ≤ D) (hb : n ≤ B) :
    excess D n (Z B n) ≤ step B n := by
  rw [← diag B hn]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : (n:ℝ) ≤ B := by exact_mod_cast hb
  rcases le_total D B with le|le
  · suffices h : ∀ j : ℕ, D ≤ j → j ≤ B → excess D n (Z B n) ≤ excess j n (Z B n) from
      h B le le_rfl
    intro j h hj
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      refine (ih (by omega)).trans ?_
      rw [Nat.cast_succ]
      apply step_left hn (by exact_mod_cast hd.trans h)
      apply Z_decr hn' _ (by exact_mod_cast hj)
      exact_mod_cast (by omega : n ≤ j+1)
  · have hu : Z B n < 1 := (Z_le_half hn' hb').trans_lt (by norm_num)
    induction D,le using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      rw [Nat.cast_succ]
      refine le_trans ?_ (ih (by omega))
      apply step_right hn (by exact_mod_cast hb.trans h) _ hu
      exact Z_decr hn' hb' (by exact_mod_cast h)

end Schrijver.Open
