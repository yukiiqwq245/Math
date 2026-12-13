import Schrijver.FourPrice

/-! # Four adjacent comparisons give a common margin of 1/500 -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset
open scoped Classical

open _root_.Schrijver.Bound Loop


def bonus (d a : ℕ) : ℚ :=
  ((d:ℚ)-a)/(2*((d:ℚ)-1)^2*((a:ℚ)-1))*(23/12)

theorem bonus_cast (d a : ℕ) : (bonus d a:ℝ) = corr d a * savings 4 := by
  rw [savings_harmonic,bonus,corr]
  norm_num [harmonic,List.range_succ]

abbrev shortTests (d : ℕ) : Prop :=
  separated (fourCell d) (fourCell (d-2)) ∧
  separated (aa d +ᵇ exactQ (1/500)) ((4:ℚ) •ᵇ
    (fourCell (d-2) -ᵇ fourCell d +ᵇ exactQ (bonus d (d-2))))

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
theorem short6 : shortTests 6 := by decide +kernel
theorem short8 : shortTests 8 := by decide +kernel
theorem short10 : shortTests 10 := by decide +kernel
theorem short12 : shortTests 12 := by decide +kernel

theorem short_values {d : ℕ} (hd : 6 ≤ d) (hu : d ≤ 12) (he : Even d) :
    recovered d 4 < recovered (d-2) 4 ∧ alpha d + 1/500 < 4*Q d 4 (d-2) := by
  have h : shortTests d := by
    obtain ⟨k,hk⟩ := he
    have : d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact short6
    · exact short8
    · exact short10
    · exact short12
  have h1 := And.intro (Bound.lt h.1) (Bound.lt h.2)
  have ha : 2 ≤ d ∧ Even d := ⟨by omega,he⟩
  have hb := prev_even (by omega : 4 ≤ d) he
  simp only [times,plus,minus,exactQ,four_val (by omega : 4 ≤ d) he,
    four_val (by omega : 4 ≤ d-2) hb.2,alpha_cell ha,bonus_cast] at h1
  push_cast at h1
  exact h1

end Schrijver.Scalar
