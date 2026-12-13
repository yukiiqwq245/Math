import Schrijver.TotalMean
import Schrijver.Estimates

/-! # Elementary bounds for the node and edge polynomials -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {r : ℝ}

def tilt (r : ℝ) := 1/2 + 1/r

theorem tilt_bounds (hr : 21 ≤ r) : 1/2 ≤ tilt r ∧ tilt r ≤ 1 := by
  have hp : 0 < r := by linarith
  unfold tilt
  constructor
  · linarith [one_div_pos.mpr hp]
  · field_simp; linarith

theorem nodes_lower (hr : 21 ≤ r) :
    1/2-3/(2*r)+3/(2*r^2) ≤ r * nodeMean r (tilt r) := by
  have hp : 0 < r := by linarith
  norm_num [nodeMean,tilt,sineM]
  field_simp
  rw [← sub_nonneg]
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hr
  ring_nf
  positivity

theorem edges_upper (hr : 21 ≤ r) :
    r*(r-1)/2 * edgeMean r ≤ 1/4-1/(4*r)+19/(10*r^2) := by
  have hp : 0 < r := by linarith
  have h2 : 0 < r-2 := by linarith
  have h4 : 0 < r-4 := by linarith
  have h6 : 0 < r-6 := by linarith
  norm_num [edgeMean,tanM]
  field_simp
  rw [← sub_nonneg]
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hr
  ring_nf
  positivity

theorem mean_estimate (hr : 21 ≤ r) :
    1/4 - 5/(4*r) - 2/(5*r^2) ≤ meanGain r (tilt r) := by
  unfold meanGain
  exact le_trans (le_of_eq (by ring)) (sub_le_sub (nodes_lower hr) (edges_upper hr))

theorem mean_pos (hr : 21 ≤ r) : 0 < meanGain r (tilt r) := by
  refine lt_of_lt_of_le ?_ (mean_estimate hr)
  have hp : 0 < r := by linarith
  field_simp
  nlinarith

end Schrijver.Circular
