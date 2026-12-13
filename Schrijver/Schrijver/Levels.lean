import Schrijver.Local

/-! # Telescoping the two local estimates over a row -/
noncomputable section
namespace Schrijver.Open

theorem local_bounds {D j : ℝ} (hj : 2 ≤ j) (hd : j ≤ D) :
    (j+1)*F (ratio D) (nextArg D j) - j*F (ratio D) (nextArg D (j-1)) ≤
      row D j - row (D+1) j ∧
    row D j - row (D+1) j ≤
      (j+1)*F (ratio D) (arg D j) - j*F (ratio D) (arg D (j-1)) := by
  have h0 : 0 < D := by linarith
  have h1 : 1 ≤ j := by linarith
  have h2 : 1 ≤ j-1 := by linarith
  have h3 : j-1 ≤ j := by linarith
  have h4 : j-1 ≤ D := by linarith
  have hx := arg_lt h1 hd
  have hu := arg_lt h2 h4
  have hb := (next_le h1 hd).trans_lt hx
  have hv := (next_le h2 h4).trans_lt hu
  have hr := ratio_nn h0
  have hs := ratio_le h0
  rw [row,row,← arg_next h0]
  exact ⟨lower_f (by linarith) hx hv hb hr hs (lower_alg hj hd),
    upper_f (by linarith) (arg_nn h2 h4) hx (arg_inc h2 h3 hd) hb hr hs (upper_alg hj hd)⟩

theorem totals {D : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D) :
    ((n:ℝ)+1)*F (ratio D) (nextArg D n) ≤ tot D n - tot (D+1) n ∧
    tot D n - tot (D+1) n ≤ ((n:ℝ)+1)*F (ratio D) (arg D n) := by
  induction n,hn using Nat.le_induction with
  | base => simp [nextArg,F]
  | succ n h ih =>
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast h
    push_cast at hd ⊢
    obtain ⟨hl,hu⟩ := ih (by linarith)
    obtain ⟨h2,h3⟩ := local_bounds (by linarith : 2 ≤ (n:ℝ)+1) hd
    rw [add_sub_cancel_right] at h2 h3
    rw [tot_add,tot_add]
    constructor <;> linarith only [hl,hu,h2,h3]

theorem cost_diff {D n z : ℝ} (hd : 0 < D) :
    cost D n z - cost (D+1) n z = F (ratio D) (n*z/D)/n := by
  rw [cost,cost,F,ratio_mul hd,sub_div]

theorem step_left {D z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D)
    (hz : z ≤ Z (D+1) n) :
    excess D n z ≤ excess (D+1) n z := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hp : 0 < D := by linarith
  have ht := (totals hn hd).1
  have hf : F (ratio D) ((n:ℝ)*z/D) ≤ F (ratio D) (nextArg D n) :=
    F_inc (ratio_nn hp) (ratio_le hp)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn0.le) hp.le)
      ((next_le hn' hd).trans_lt (arg_lt hn' hd))
  unfold excess avg
  suffices hh : cost D n z - cost (D+1) n z ≤
      (tot D n - tot (D+1) n)/((n:ℝ)*(n+1)) by
    rw [sub_div] at hh
    linarith only [hh]
  rw [cost_diff hp]
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]

theorem step_right {D z : ℝ} {n : ℕ} (hn : 1 ≤ n) (hd : (n:ℝ) ≤ D)
    (hz : Z D n ≤ z) (hu : z < 1) :
    excess (D+1) n z ≤ excess D n z := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hp : 0 < D := by linarith
  have ht := (totals hn hd).2
  have hf : F (ratio D) (arg D n) ≤ F (ratio D) ((n:ℝ)*z/D) :=
    F_inc (ratio_nn hp) (ratio_le hp)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hn0.le) hp.le)
      ((scale_le hn' hd ((Z_nn hn' hd).trans hz)).trans_lt hu)
  unfold excess avg
  suffices hh : (tot D n - tot (D+1) n)/((n:ℝ)*(n+1)) ≤
      cost D n z - cost (D+1) n z by
    rw [sub_div] at hh
    linarith only [hh]
  rw [cost_diff hp]
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]

end Schrijver.Open
