import Schrijver.Scalar

/-! # The eight rounded entries
Each number is in units of 1/1000.  The scope of the certificate is the
analytic formula for A with the indicated integer counts as inputs.
The identification of the counts with the graph definition is separate.
-/
namespace Schrijver.Scalar
noncomputable section
open _root_.Schrijver.Bound

def counts : ℕ → ℕ
  | 2 => 2
  | 4 => 24
  | 6 => 2640
  | 8 => 3230080
  | 10 => 48251508480
  | 12 => 9307700611292160
  | _ => 0

def printed : ℕ → ℕ
  | 4 => 285
  | 6 => 481
  | 8 => 623
  | 10 => 735
  | 12 => 827
  | 14 => 1038
  | 16 => 1105
  | 18 => 1165
  | _ => 0

def band (d : ℕ) : Box :=
  ⟨(2*(printed d:ℚ)-1)/2000,(2*(printed d:ℚ)+1)/2000⟩

abbrev RowOK (d : ℕ) : Prop :=
  (A d (counts d)).box.narrow (band d).lo (band d).hi

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem row4 : RowOK 4 := by decide +kernel
theorem row6 : RowOK 6 := by decide +kernel
theorem row8 : RowOK 8 := by decide +kernel
theorem row10 : RowOK 10 := by decide +kernel
theorem row12 : RowOK 12 := by decide +kernel
theorem row14 : RowOK 14 := by decide +kernel
theorem row16 : RowOK 16 := by decide +kernel
theorem row18 : RowOK 18 := by decide +kernel

theorem row_ok {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) : RowOK d := by
  obtain ⟨_,_,k,hk⟩ := h
  have : d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row4
  · exact row6
  · exact row8
  · exact row10
  · exact row12
  · exact row14
  · exact row16
  · exact row18

theorem table {d : ℕ} (h : 4 ≤ d ∧ d ≤ 18 ∧ Even d) :
    |1000 * (A d (counts d)).val - printed d| ≤ 1/2 := by
  have hh : (band d).Has (A d (counts d)).val := (A d (counts d)).sound.widen (row_ok h)
  simp only [Box.Has, band] at hh
  push_cast at hh
  rw [abs_le]; constructor <;> linarith

/-- Use the coarse cell, not the underlying high-precision evaluation,
in every scalar comparison for d from 4 to 18. -/
def aCell (d : ℕ) : Bound :=
  ⟨(A d (counts d)).val,
    if 4 ≤ d ∧ d ≤ 18 ∧ Even d then band d else (A d (counts d)).box,
    by
      split
      next h => exact (A d (counts d)).sound.widen (row_ok h)
      next => exact (A d (counts d)).sound⟩

def aa (d : ℕ) := (1/(d:ℚ)) •ᵇ aCell d
def BB (d : ℕ) := (-1) •ᵇ L d (counts d) -ᵇ aa d
def bb (d : ℕ) := (1/(d:ℚ)) •ᵇ BB d
def PP (d : ℕ) := P d (counts d)
def rr (d : ℕ) := (1/((d:ℚ)-1)) •ᵇ (G d -ᵇ PP d +ᵇ bb d)

theorem aa_eq {d : ℕ} (hd : 0 < d) : (aa d).val = (a d (counts d)).val := by
  change (↑((1:ℚ)/d):ℝ) * ((↑(d:ℚ):ℝ) * (a d (counts d)).val) = _
  push_cast
  field_simp

theorem BB_eq {d : ℕ} (hd : 0 < d) : (BB d).val = (B d (counts d)).val := by
  change (↑(-1:ℚ):ℝ) * (L d (counts d)).val - (aa d).val = _
  rw [aa_eq hd]
  change _ - ((↑(-1:ℚ):ℝ) * (L d (counts d)).val -
    (↑(d:ℚ):ℝ) * (b d (counts d)).val) = (↑(d:ℚ):ℝ) * (b d (counts d)).val
  ring

theorem bb_eq {d : ℕ} (hd : 0 < d) : (bb d).val = (b d (counts d)).val := by
  change (↑((1:ℚ)/d):ℝ)*(BB d).val = _
  rw [BB_eq hd]
  change _ * ((↑(d:ℚ):ℝ) * (b d (counts d)).val) = _
  push_cast
  field_simp

theorem rr_eq {d : ℕ} (hd : 0 < d) : (rr d).val = (r d).val := by
  change (↑((1:ℚ)/((d:ℚ)-1)):ℝ) * ((G d).val - (PP d).val + (bb d).val) = _
  rw [bb_eq hd]
  simp only [r, b, PP, Bound.times, Bound.minus]
  ring

end
end Schrijver.Scalar
