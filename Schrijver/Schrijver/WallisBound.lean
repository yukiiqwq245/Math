import Schrijver.Wallis

/-! The integer Wallis estimate with an explicit third-order remainder. -/
noncomputable section
namespace Schrijver.Wallis

def R (n : ℕ) := 1/(24*(n:ℝ)^3)

theorem compare {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    err (n+2*k) ≤ err n ∧ err n - R n ≤ err (n+2*k) - R (n+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := error_step (show 1 ≤ n+2*k by omega)
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨hs.1.trans ih.1,ih.2.trans ?_⟩
    rw [R,R,Nat.cast_add (n+2*k),Nat.cast_ofNat]
    linarith only [hs.2]

theorem late (n : ℕ) {a : ℝ} (h : 0 < a) :
    ∃ k : ℕ, 1/(2*(((n+2*k:ℕ):ℝ))) < a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
  have hk' : 0 < (k:ℝ) := (by positivity : 0 < 1/a).trans hk
  refine ⟨k,?_⟩
  push_cast
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ h] at hk
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) h.le]

theorem wallis {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ err n ∧ err n ≤ 1/(24*(n:ℝ)^3) := by
  constructor
  · by_contra! h
    obtain ⟨k,hk⟩ := late n (neg_pos.mpr h)
    have hp := (error_bounds (show 1 ≤ n+2*k by omega)).1
    linarith only [hp,hk,(compare hn k).1]
  · change err n ≤ R n
    by_contra! h
    obtain ⟨k,hk⟩ := late n (sub_pos.mpr h)
    have hp := (error_bounds (show 1 ≤ n+2*k by omega)).2
    have hr : 0 ≤ R (n+2*k) := by unfold R; positivity
    linarith only [hp,hk,hr,(compare hn k).2]

end Schrijver.Wallis
