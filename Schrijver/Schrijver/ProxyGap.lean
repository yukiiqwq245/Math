import Schrijver.ProxyDiff

/-! # A two-step lower bound without midpoint integration -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar Wallis

theorem proxy_lower {d : ℝ} (hd : 20 ≤ d) :
    log d-153/100 < d^2/2*(barFun (d-1)-barFun (d+1)+log (d-1)-log d) := by
  have h1 : 1 < d := by linarith
  have hp : 0 < d := by linarith
  have hn : 0 < d-1 := by linarith
  have hm : 0 < d+1 := by linarith
  let R := (d-1)*(d+1)
  have hR : 0 < R := mul_pos hn hm
  have hl : log d-1/(d-1) ≤ log (d-1) := by
    have h := Est.tangent hp hn
    rw [show d-(d-1)=1 by ring] at h
    linarith
  have hlt : 0 < log d-153/100 := by linarith [(Est.range18 (by linarith : 18 ≤ d)).1]
  have hdiff : 0 ≤ (d/4-2)/R := div_nonneg (by linarith) hR.le
  calc
    _ ≤ d^2/R*(log d-153/100) := le_mul_of_one_le_left hlt.le (by
      rw [le_div_iff₀ hR]; dsimp [R]; nlinarith)
    _ < d^2/R*(log d+C-7/4+(d/4-2)/R) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith [Est.C_range.1]
    _ = d^2/2*(-(1/R)/2-(2*d/R)/(d+1) +
        2*(log d-1/(d-1)+C-1/2)/R+d/(2*R^2)) := by
      unfold R
      field_simp
      ring
    _ ≤ d^2/2*((log (d-1)+log (d+1)-2*log d)/2-(log (d+1)-log (d-1))/(d+1) +
        2*(log (d-1)+C-1/2)/R+d/(2*R^2)) := by
      have hu : log (d+1) - log (d-1) ≤ 2*d/R := two_step h1
      have hh : -(1/R) ≤ log (d-1)+log (d+1)-2*log d := three_logs h1
      gcongr
    _ = _ := by
      rw [proxy_exact h1]
      unfold R
      field_simp
      ring

theorem h_val {d : ℕ} (he : Even d) : (h d:ℝ) = Angle.H d := by
  obtain ⟨k,hk⟩ := he
  rw [show d=2*k by omega,Angle.H_even]
  rfl

theorem potential_diff {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
    log d-153/100 < (d:ℝ)^2/2*(potential (d-2)-potential d) := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, d = a+2 := ⟨d-2,by omega⟩
  have ha := (prev_even (by omega : 4 ≤ a+2) he).2
  rw [potential,potential,bar_large (by omega : 12 < a+2-2),bar_large (by omega : 12 < a+2),
    h_val ha,h_val he,Nat.add_sub_cancel,Angle.H_step,
    log_mul (by positivity) (Angle.H_pos _).ne',log_div (by positivity) (by positivity)]
  have hh := proxy_lower (show (20:ℝ) ≤ (↑(a+2:ℕ) : ℝ) by exact_mod_cast hd)
  push_cast at hh ⊢
  rw [show (a:ℝ)+2-1=a+1 by ring] at hh
  linarith only [hh]

end Schrijver.Profile
