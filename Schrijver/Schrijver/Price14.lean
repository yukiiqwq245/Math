import Schrijver.RealCells
import Schrijver.Fast15

/-! # Exact comparisons at degree fourteen -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset
open scoped Classical

open _root_.Schrijver.Bound Loop

open Schrijver.Fast15

def N15 : ℕ := 24061983498249428379648
theorem count15 : N15 = tournament (14+1) := tournament15.symm

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def test14 : Prop :=
  separated (exactQ (63/100000)) (excessCell 14 N15) ∧
  separated (excessCell 14 N15) (exactQ (64/100000)) ∧
  separated (exactQ 0) (lossCell 14 N15) ∧
  separated (fullCell 14 N15) (fullCell 12 (counts 12)) ∧
  separated (lossCell 14 N15 +ᵇ exactQ (1/1000))
    ((4:ℚ) •ᵇ adjustedCell 14 11 12 N15 (counts 12)) ∧
  separated (lossCell 14 N15 +ᵇ exactQ (1/200))
    ((5:ℚ) •ᵇ adjustedCell 14 4 12 N15 (counts 12))

theorem test14_ok : test14 := by
  unfold test14
  decide +kernel

theorem prices14 :
    63/100000 < surplus 14 ∧ surplus 14 < 64/100000 ∧
    0 < loss 14 ∧ price 14 < price 12 ∧
    loss 14 + 1/1000 < 4*adjusted 14 11 12 ∧
    loss 14 + 1/200 < 5*adjusted 14 4 12 := by
  obtain ⟨f,g,j,b,c,e⟩ := test14_ok
  have h := And.intro (Bound.lt f) (And.intro (Bound.lt g) (And.intro (Bound.lt j)
    (And.intro (Bound.lt b) (And.intro (Bound.lt c) (Bound.lt e)))))
  have hc := low_count (d:=12) (by decide)
  have ha : Even 12 := by decide
  have he : Even 14 := by decide
  simp only [plus,times,exactQ,full_val ha hc,full_val he count15,
    excess_val (by decide : 2 ≤ 14) he count15,loss_val (by decide : 2 ≤ 14) he count15,
    adjusted_val (by decide : 1 ≤ 14) he (by decide : 1 ≤ 4) count15
      (by decide : 1 ≤ 12) ha hc,
    adjusted_val (by decide : 1 ≤ 14) he (by decide : 1 ≤ 11) count15
      (by decide : 1 ≤ 12) ha hc] at h
  push_cast at h
  exact h

theorem enough14 : Enough 14 :=
  enough_of_excess (by decide) (by linarith only [prices14.1])

end Schrijver.Scalar
