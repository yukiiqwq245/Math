import Schrijver.EntryGain

/-! # The two-deletion shortcut at degree four -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset
open scoped Classical

open _root_.Schrijver.Bound

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem four_gap : alpha 4 < 2*gap 4 := by
  have ha : separated (aa 4) ((2:ℚ) •ᵇ delta 4) := by decide +kernel
  have h1 : 2 ≤ 4 ∧ Even 4 := by decide
  have h2 : 2 ≤ 4-2 ∧ Even (4-2) := by decide
  have hh := Bound.lt ha
  simp only [times,delta,minus,alpha_cell h1,beta_cell h1,beta_cell h2] at hh
  push_cast at hh
  exact hh

theorem four_win : alpha 4-gap 4 < beta (4-2) - smallR 4 - log ((4:ℝ)/(4-1))/2 := by
  have ha : separated (aa 4 -ᵇ delta 4)
      (bb (4-2) -ᵇ rr 4 -ᵇ (1/2:ℚ) •ᵇ logQ (4/(4-1))) := by decide +kernel
  have h1 : 2 ≤ 4 ∧ Even 4 := by decide
  have h2 : 2 ≤ 4-2 ∧ Even (4-2) := by decide
  have hh := Bound.lt ha
  simp only [times,delta,minus,logQ,alpha_cell h1,beta_cell h1,beta_cell h2,r_cell h1.1] at hh
  push_cast at hh
  rw [gap]
  linarith only [hh]

end Schrijver.Scalar
