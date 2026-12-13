import Schrijver.Round
import Schrijver.PairBounds

/-! # Finite part of the scalar estimates

All inputs are evaluated using the certified reduced logarithm, with
the sole A-column rounded out to the full printed cell. The kernel
only runs a decidable comparison of rationals.
-/
namespace Schrijver.Scalar
noncomputable section
open _root_.Schrijver.Bound
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def delta (d : ℕ) : Bound := bb (d-2) -ᵇ bb d

abbrev separated (x y : Bound) := x.box.hi < y.box.lo
def testValue (x y : Bound) := x.val < y.val

abbrev checks (R : Bound → Bound → Prop) (d : ℕ) :=
  R (exactQ 0) (bb d) ∧
  R (bb d +ᵇ rr d) (bb (d-2) +ᵇ rr (d-2)) ∧
  R ((-2) •ᵇ C -ᵇ logQ (h d)) (((d:ℚ)-1) •ᵇ bb (d-2)) ∧
  R ((3/2) •ᵇ aCell d) ((d:ℚ)^2 •ᵇ delta d) ∧
  R (exactQ (7/12)) ((d:ℚ) •ᵇ (bb (d-2) +ᵇ (1/2) •ᵇ delta d -ᵇ rr d -ᵇ (1/2) •ᵇ aa d)) ∧
  R (exactQ (4/9)) ((d:ℚ) •ᵇ (bb (d-2) +ᵇ delta d -ᵇ aa d)) ∧
  R (X d -ᵇ exactQ (153/100)) (((d:ℚ)^2 / 2) •ᵇ (PP (d-2) -ᵇ PP d)) ∧
  R (rr d) (aa d) ∧
  R (exactQ (1/(9*((d:ℚ)-1)))) (aa d) ∧
  R ((2:ℚ) •ᵇ aa d +ᵇ bb d -ᵇ rr d) (exactQ (23/80)) ∧
  R ((2:ℚ) •ᵇ (aa d +ᵇ bb d -ᵇ rr d)) (exactQ (23/80 + 4/(9*((d:ℚ)-1)))) ∧
  R (exactQ (7/12)) (BB d -ᵇ aCell d +ᵇ (d:ℚ) •ᵇ rr d) ∧
  R ((2:ℚ) •ᵇ PP d) (BB d)

abbrev cross (d : ℕ) : Prop :=
  let t : ℚ := 7/(12*(d:ℚ))
  0 < I d ∧ ((1-z d)*(I d)^2 < (1+t+t^2/2)^2)

abbrev passed (d : ℕ) := checks separated d ∧ cross d

theorem pass4 : passed 4 := by decide +kernel
theorem pass6 : passed 6 := by decide +kernel
theorem pass8 : passed 8 := by decide +kernel
theorem pass10 : passed 10 := by decide +kernel
theorem pass12 : passed 12 := by decide +kernel
theorem pass14 : passed 14 := by decide +kernel
theorem pass16 : passed 16 := by decide +kernel
theorem pass18 : passed 18 := by decide +kernel

theorem all_pass {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : passed d := by
  obtain ⟨_,_,k,hk⟩ := h
  have : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass4
  · exact pass6
  · exact pass8
  · exact pass10
  · exact pass12
  · exact pass14
  · exact pass16
  · exact pass18

theorem checked {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : checks testValue d := by
  obtain ⟨a,b,c,e,f,g,i,j,k,l,m,n,p⟩ := (all_pass h).1
  exact ⟨lt a,lt b,lt c,lt e,lt f,lt g,lt i,lt j,lt k,lt l,lt m,lt n,lt p⟩

end
end Schrijver.Scalar
