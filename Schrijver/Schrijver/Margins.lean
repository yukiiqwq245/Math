import Schrijver.SharpMove
import Schrijver.RealCells

/-! # A reduced test for fixed stopping times -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset
open scoped Classical

open _root_.Schrijver.Bound Loop


variable {d a k t N M : ℕ}

def extraQ (d a : ℕ) : ℚ := ((d:ℚ)-a)/(8*((d:ℚ)-1)^2*((a:ℚ)-1))
def improvedCell (d t a N M : ℕ) :=
  adjustedCell d t a N M +ᵇ exactQ (extraQ d a)

theorem improved_val (hd : 1 ≤ d) (he : Even d) (ht : 1 ≤ t) (hc : N = tournament (d+1))
    (ha : 1 ≤ a) (he' : Even a) (hc' : M = tournament (a+1)) :
    (improvedCell d t a N M).val = improved d t a := by
  rw [improvedCell,improved]
  simp only [plus,exactQ,extraQ,adjusted_val hd he ht hc ha he' hc',corr]
  push_cast
  rw [div_div,show (8:ℝ)*((d:ℝ)-1)^2*((a:ℝ)-1)=2*((d:ℝ)-1)^2*((a:ℝ)-1)*4 by ring]

abbrev listed (d N : ℕ) := 2 ≤ d ∧ Even d ∧ N = tournament (d+1)

def preciseLoss (d N : ℕ) :=
  Scalar.a d (counts d) -ᵇ ((d:ℚ)+1) •ᵇ excessCell d N

theorem preciseLoss_val (hd : listed d N) : (preciseLoss d N).val = loss d := by
  simp only [preciseLoss,minus,times,loss,alpha_eq ⟨hd.1,hd.2.1⟩,excess_val hd.1 hd.2.1 hd.2.2]
  push_cast
  rfl

abbrev cleared (d k t a N M : ℕ) (r : ℚ) :=
  separated (preciseLoss d N +ᵇ exactQ r) ((k:ℚ) •ᵇ improvedCell d t a N M)

theorem low_listed (hd : 2 ≤ d ∧ d ≤ 12 ∧ Even d) : listed d (counts d) :=
  ⟨hd.1,hd.2.2,low_count hd⟩

theorem clear_val {r : ℚ} (hd : listed d N) (ha : listed a M) (ht : 1 ≤ t)
    (hm : cleared d k t a N M r) :
    loss d + r < k * improved d t a := by
  have hh := Bound.lt hm
  simp only [plus,times,exactQ,preciseLoss_val hd,
    improved_val (le_trans (by decide : 1 ≤ 2) hd.1) hd.2.1 ht hd.2.2
      (le_trans (by decide : 1 ≤ 2) ha.1) ha.2.1 ha.2.2] at hh
  push_cast at hh
  exact hh

abbrev decreasing (d a N M : ℕ) :=
  separated (exactQ 0) (excessCell d N) ∧
  separated (exactQ 0) (lossCell d N) ∧
  separated (fullCell d N) (fullCell a M)

theorem dec_val (hd : listed d N) (ha : listed a M) (hm : decreasing d a N M) :
    Enough d ∧ 0 < loss d ∧ price d < price a := by
  have hh := And.intro (Bound.lt hm.1) (And.intro (Bound.lt hm.2.1) (Bound.lt hm.2.2))
  simp only [exactQ,Rat.cast_zero,excess_val hd.1 hd.2.1 hd.2.2,
    loss_val hd.1 hd.2.1 hd.2.2,full_val hd.2.1 hd.2.2,full_val ha.2.1 ha.2.2] at hh
  exact ⟨enough_of_excess hd.2.1 hh.1.le,hh.2⟩

end Schrijver.Scalar
