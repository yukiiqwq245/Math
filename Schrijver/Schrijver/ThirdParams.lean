import Schrijver.Delete
import Schrijver.OpenVertex

/-! # The cost increment from two repeated factors -/
noncomputable section
namespace Schrijver.Deletion
open Real Finset
open scoped Classical

theorem third_params {D L : ℝ} (hd : 3 ≤ D) (hs : 0 ≤ L)
    (hu : L ≤ (D-2)^2/(3*D)) :
    0 ≤ (5/9+L)/D ∧ (5/9+L)/D < 1 ∧ L/D < 1 ∧
    Open.G ((5/9+L)/D) - Open.G (L/D) < 4/(9*(D+1)) := by
  have hp : 0 < D := by linarith
  have hb : 0 < 6*D^2+7*D-12 := by nlinarith
  rw [le_div_iff₀ (by positivity)] at hu
  have h1 : 0 < D-5/9-L := by
    apply pos_of_mul_pos_right _ hp.le
    nlinarith only [hu,hb]
  have hx : (5/9+L)/D < 1 := by rw [div_lt_iff₀ hp]; linarith
  have hy : L/D < 1 := by rw [div_lt_iff₀ hp]; linarith
  refine ⟨by positivity,hx,hy,?_⟩
  have h2 : (1-L/D)/(1-(5/9+L)/D) = 1+5/9/(D-5/9-L) := by
    have hv := sub_pos.mpr hx
    rw [div_eq_iff hv.ne']
    rw [show 1-(5/9+L)/D = (D-5/9-L)/D by field_simp; ring]
    rw [← mul_div_assoc,add_mul,div_mul_cancel₀ _ h1.ne']
    field_simp
    ring
  have h3 : 1+5/9/(D-5/9-L) ≤ 1+5*D/(6*D^2+7*D-12) := by
    have hp' : (5:ℝ)/9/(D-5/9-L) ≤ 5*D/(6*D^2+7*D-12) := by
      rw [div_le_div_iff₀ h1 hb]
      linarith only [hu]
    exact add_le_add le_rfl hp'
  have h4 := log_le_log (div_pos (sub_pos.mpr hy) (sub_pos.mpr hx)) (h2.le.trans h3)
  rw [log_div (sub_pos.mpr hy).ne' (sub_pos.mpr hx).ne'] at h4
  rw [Open.G,Open.G,lt_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ D+1),third_log hd]

theorem cap_three {D a s : ℕ} (_hd : 3 ≤ D) (ha : a ≤ D+1)
    (hs : s+2 = a) (_hp : 1 ≤ s) :
    Open.Z (↑(a-1:ℕ)) s ≤ ((D:ℝ)-2)/(3*D) := by
  have h1 : a-1 = s+1 := by omega
  have h2 : (s:ℝ)+1 ≤ D := by exact_mod_cast (by omega : s+1 ≤ D)
  rw [Open.Z,h1,Nat.cast_succ,show (s:ℝ)+1+2-s = 3 by ring]
  have h3 : (0:ℝ) < D := by linarith [Nat.cast_nonneg (α:=ℝ) s]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h2]

end Schrijver.Deletion
