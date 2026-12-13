import Schrijver.Extra
import Schrijver.Neighbour

/-! # All degree tests, without an upper cutoff -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar

theorem pairs_high {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
    smallR d < alpha d ∧ 1/(9*((d:ℝ)-1)) < alpha d ∧
    2*alpha d+beta d-smallR d < 23/80 ∧
    2*(alpha d+beta d-smallR d) < 23/80+4/(9*((d:ℝ)-1)) := by
  have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hn : 0 < (d:ℝ)-1 := by linarith
  have ha := bounds (by omega : 16 ≤ d) he
  have hb := upper_B (by omega : 18 ≤ d) he
  have hr := r_bounds (by omega : 18 ≤ d)
  have h1 : 1 < d*alpha d := by linarith [ha.VA,D_lower h]
  have h2 : (d:ℝ)*(1/(9*((d:ℝ)-1))) < 1 := by field_simp; linarith
  have h3 : (d:ℝ)*(2*alpha d+beta d-smallR d) < d*(23/80:ℝ) := by
    linarith only [ha.AV,hb,hr.1,Est.C_range.2,(Est.range20 h).2,h]
  have h4 : (d:ℝ)*(2*(alpha d+beta d-smallR d)) < d*(23/80:ℝ) := by
    linarith only [ha.AV,hb,hr.1,Est.C_range.2,(Est.range20 h).2,h]
  exact ⟨lt_of_mul_lt_mul_left (by linarith [hr.2] : d*smallR d < (d:ℝ)*alpha d) hp.le,
    lt_of_mul_lt_mul_left (h2.trans h1) hp.le,lt_of_mul_lt_mul_left h3 hp.le,
    (lt_of_mul_lt_mul_left h4 hp.le).trans (lt_add_of_pos_right _ (by positivity))⟩

theorem corr_high {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
    2*potential d < d*beta d := by
  have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have h1 := (separated_B h (bounds (by omega) he).AV (lower_B (by omega) he)).1
  have ht := (T_small (by omega : 18 ≤ d)).2
  have hb := B_pos (by omega) he
  have hu : 4*beta d ≤ d*beta d := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ (d:ℝ)) hb.le
  have hx : potential d = beta d+openSum d/d := by unfold beta; ring
  have hv : openSum d/d < beta d := (div_lt_iff₀ hp).mpr (by linarith)
  linarith only [hu,hx,hv]

theorem high {d : ℕ} (hd : 20 ≤ d) (he : Even d) : Tests d := by
  have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have h0 : 18 ≤ d := by omega
  have hp : 0 < (d:ℝ) := by linarith
  have ha := bounds (by omega : 16 ≤ d) he
  have hV := (separated_B h ha.AV (lower_B h0 he)).2
  have hr := r_bounds h0
  have hg := gap_bound hd he
  have hl := extra hd he
  have hu := pairs_high hd he
  refine ⟨B_pos h0 he,?_,open_full hd he,hg,hl.1,hl.2,potential_diff hd he,
    hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,?_,corr_high hd he⟩
  · have h1 : 0 < (d:ℝ)*alpha d := by linarith only [D_lower h,ha.VA]
    have h2 := pos_of_mul_pos_right (lt_trans (mul_pos (by norm_num) h1) hg) (sq_nonneg _)
    have h3 := r_fall (by omega : 18 ≤ d-2)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ d)] at h3
    rw [gap] at h2
    linarith only [h2,h3]
  · linarith only [hV,hr.1]

end Schrijver.Profile

namespace Schrijver.Scalar

theorem tests {d : ℕ} (hd : 4 ≤ d) (he : Even d) : Tests d := by
  by_cases hh : d ≤ 18
  · exact finite_tests ⟨hd,hh,he⟩
  · refine _root_.Schrijver.Profile.high ?_ he
    obtain ⟨k,hk⟩ := he
    omega

end Schrijver.Scalar
