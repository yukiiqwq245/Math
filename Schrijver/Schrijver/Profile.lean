import Schrijver.VBounds

/-! # The full range of the two-sided bounds in (14) -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar Wallis

theorem next_log {d : ℝ} (hp : 0 < d) :
    1/d-1/(2*d^2) ≤ log (d+1) - log d ∧ log (d+1)-log d ≤ 1/d := by
  have h := Est.quadratic (by positivity : 0 ≤ 1/d)
  rw [show 1+1/d = (d+1)/d by field_simp,log_div (by positivity) hp.ne'] at h
  have hh := Est.tangent (by positivity : 0 < d+1) hp
  rw [show d+1-d = 1 by ring] at hh
  refine ⟨?_,hh⟩
  refine le_trans (le_of_eq ?_) h
  ring

theorem correction {d : ℝ} (hd : 18 ≤ d) :
    (log (d+1)+C-1/2)/(d+1) ≤ (log d+C-1/2)/d := by
  have hp : 0 < d := by linarith
  have ht := (le_div_iff₀ hp).mp (next_log hp).2
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [ht,Est.C_range.1,(Est.range18 hd).1]

theorem lower_B {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
    log d/2+C-(3*log d-2)/(2*d) < (d:ℝ)*beta d := by
  have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have ha := (V_bounds hd he).1
  rw [V] at ha
  have hu : alpha d < (log d/2-1/4)/d := by rw [lt_div_iff₀ hp]; linarith
  have hf : 1/(8*((d:ℝ)+1)^2) ≤ 1/(8*(d:ℝ)^2) := by gcongr; linarith
  have hv : 0 < (1/4-C)-3/(8*(d:ℝ)) := by
    have hx : 3/(8*(d:ℝ)) ≤ 3/(8*18) := by gcongr
    linarith [Est.C_range.2]
  have hr : log d/2+C-(3*log d-2)/(2*d) <
      log d/2+C+(1/d-1/(2*(d:ℝ)^2))/2 -
      (log d+C-1/2)/d-1/(8*(d:ℝ)^2) - (log d/2-1/4)/d := by
    have hh := div_pos hv hp
    field_simp at hh ⊢
    linarith only [hh]
  rw [B_identity,bar_large (by omega : 12 < d),barFun]
  linarith only [hr,hu,hf,correction h,(next_log hp).1]

theorem upper_B {d : ℕ} (hd : 18 ≤ d) (he : Even d) :
    (d:ℝ)*beta d < log d/2+C := by
  have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have ha := (V_bounds hd he).2
  rw [V] at ha
  have hu : (1/(d:ℝ))/2 < alpha d := by
    rw [div_right_comm,div_lt_iff₀ hp]
    linarith [(Est.range18 h).1]
  have ht : 0 ≤ log ((d:ℝ)+1)+C-1/2 := by
    linarith [Est.C_range.1,(Est.range18 (by linarith : 18 ≤ (d:ℝ)+1)).1]
  have hf : 0 ≤ (log ((d:ℝ)+1)+C-1/2)/(d+1) := div_nonneg ht (by positivity)
  rw [B_identity,bar_large (by omega : 12 < d),barFun]
  linarith only [hu,hf,(next_log hp).2,(by positivity : 0 ≤ 1/(8*((d:ℝ)+1)^2))]

theorem bounds {d : ℕ} (hd : 16 ≤ d) (he : Even d) : Scalar.Profile d := by
  by_cases h : 18 ≤ d
  · exact ⟨(V_bounds h he).1,(V_bounds h he).2,lower_B h he,upper_B h he⟩
  · obtain ⟨m,hm⟩ := he
    exact (boundary (by omega : d = 16 ∨ d = 18)).1

end Schrijver.Profile
