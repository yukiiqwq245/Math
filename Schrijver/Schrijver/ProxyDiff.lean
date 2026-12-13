import Schrijver.Profile
import Schrijver.Delete

/-! # Exact even differences of the clique proxy -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar Wallis

theorem two_step {d : ℝ} (hp : 1 < d) :
    log (d+1) - log (d-1) ≤ 2*d/((d-1)*(d+1)) := by
  have hn : 0 < d-1 := by linarith
  have hm : 0 < d+1 := by linarith
  have ht := Deletion.trapezoid (show 1 ≤ (d+1)/(d-1) by
    rw [le_div_iff₀ hn]; linarith)
  rw [log_div hm.ne' hn.ne'] at ht
  refine ht.trans_eq ?_
  field_simp
  ring

theorem proxy_exact {d : ℝ} (hp : 1 < d) :
    barFun (d-1)-barFun (d+1) =
      (d-1)/(2*(d+1))*(log (d+1)-log (d-1)) +
      2*(log (d-1)+C-1/2)/((d-1)*(d+1)) + d/(2*((d-1)*(d+1))^2) := by
  have hn : 0 < d-1 := by linarith
  have hm : 0 < d+1 := by linarith
  unfold barFun
  field_simp
  ring

theorem proxy_upper {d : ℝ} (hd : 20 ≤ d) :
    d*(barFun (d-1)-barFun (d+1)) < 6/5 := by
  have hp : 0 < d := by linarith
  have hn : 0 < d-1 := by linarith
  have hm : 0 < d+1 := by linarith
  have hu : log (d-1) ≤ log d-1/d := by
    have hh := Est.tangent hn hp
    rw [show d-1-d = -1 by ring, neg_div] at hh
    linarith
  rw [proxy_exact (by linarith : 1 < d)]
  calc
    _ ≤ d*((d-1)/(2*(d+1)) * (2*d/((d-1)*(d+1))) +
        2*(log d-1/d+C-1/2)/((d-1)*(d+1)) + d/(2*((d-1)*(d+1))^2)) := by
      gcongr
      exact two_step (by linarith)
    _ = 1+2*d*(log d+C-3/2)/((d-1)*(d+1)) + 1/(d+1)^2 +
        d^2/(2*((d-1)*(d+1))^2) := by field_simp; ring
    _ ≤ 1+2*d*((3+(d-20)/20)+226/1000-3/2)/((d-1)*(d+1)) + 1/(d+1)^2 +
        d^2/(2*((d-1)*(d+1))^2) := by
      gcongr
      · exact (Est.range20 hd).2
      · exact Est.C_range.2.le
    _ < 6/5 := by
      field_simp
      rw [← sub_pos]
      obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp hd
      ring_nf
      positivity

theorem three_logs {d : ℝ} (hd : 1 < d) :
    -(1/((d-1)*(d+1))) ≤ log (d-1)+log (d+1)-2*log d := by
  have hp : 0 < d := by linarith
  have hn : 0 < d-1 := by linarith
  have hm : 0 < d+1 := by linarith
  have h := Est.support (mul_pos hn hm) (pow_pos hp 2)
  rw [log_mul hn.ne' hm.ne',log_pow,Nat.cast_ofNat] at h
  rwa [show (d-1)*(d+1)-d^2 = -1 by ring, neg_div] at h

end Schrijver.Profile
