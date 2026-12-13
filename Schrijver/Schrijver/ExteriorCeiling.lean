import Schrijver.ExteriorBounds

/-! # Both margins for the expected cost, uniformly from degree sixteen -/
noncomputable section
namespace Schrijver.Exterior
open Real Finset Scalar Loop Network Subdivision
open scoped Classical

variable {d l E z : ℕ}

def gapFee (l z : ℕ) := capLoop l-capLink l z
def plain (d l z E : ℕ) :=
  alpha d - (log d-153/100)*(E:ℝ)/d^2 + E*capLink l z/2
def extraLoops (z : ℕ) := if z = 1 then 0 else z
def mid (d l z E : ℕ) :=
  plain d l z E + 13/20*gapFee l z*(extraLoops z:ℝ)
def ceiling (d l z E : ℕ) :=
  min (alpha d + E*capLoop l/2) (mid d l z E)

/-- The parameters needed to control the two boundary errors. -/
structure Data (d l z E : ℕ) : Prop where
  large : 16 ≤ d
  even : Even d
  width : 2*d+3 ≤ 3*l
  pos : 1 ≤ z
  cut : 3*E ≤ 2*d

namespace Data
variable (h : Data d l z E)
include h

theorem dpos : (0:ℝ) < d := by exact_mod_cast (by have := h.large; omega : 0 < d)

theorem profile : Scalar.Profile d := Profile.bounds h.large h.even

theorem coarse_fee : alpha d + E*capLoop l/2 < 21/40 :=
  coarse (by exact_mod_cast h.large) h.profile.AV
    (by exact_mod_cast h.width) (by exact_mod_cast h.cut)

theorem beta : (log d)/2+1/40 < d*Scalar.beta d :=
  lower_beta (by exact_mod_cast h.large) h.profile.lower

theorem max_beta : Scalar.beta d < 21/200 :=
  upper_beta (by exact_mod_cast h.large) h.profile.upper

theorem mid_single (hz : z = 1) : mid d l z E < z*Scalar.beta d := by
  have hd := h.dpos
  have hb := h.beta
  have hh := h.profile.AV
  have h1 : alpha d < Scalar.beta d := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [hb,hh]
  have h2 : (d:ℝ)^2*capLink l 1/2 < log d-153/100 := by
    simp only [capLink,Nat.cast_one]
    exact single (by exact_mod_cast h.large) (by exact_mod_cast h.width)
  have h3 : E*capLink l 1/2 ≤ (log d-153/100)*E/(d:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (α:=ℝ) E)]
  simp only [mid,hz,extraLoops,if_true,Nat.cast_zero,Nat.cast_one,plain]
  linarith only [h1,h3]

theorem mid_many (hz : 2 ≤ z) : mid d l z E < z*Scalar.beta d := by
  have hd := h.dpos
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast h.large
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hu : (E:ℝ)/d ≤ 2/3 := by
    rw [div_le_iff₀ hd]
    linarith only [show 3*(E:ℝ) ≤ 2*d by exact_mod_cast h.cut]
  have hh := endpoints hd' h.profile.AV h.beta hz' (by positivity : (0:ℝ) ≤ E/d) hu
  have hx := coefficient hd' (show 2*(d:ℝ)+3 ≤ 3*l by exact_mod_cast h.width)
    hz' (Nat.cast_nonneg (α:=ℝ) E)
  rw [mid,plain,extraLoops,if_neg (by omega : z ≠ 1),gapFee]
  apply lt_of_mul_lt_mul_left _ hd.le
  have he : (d:ℝ)*((log d-153/100)*E/(d:ℝ)^2) =
      (log d-153/100)*(E/(d:ℝ)) := by field_simp
  rw [capLink,capLoop]
  linarith only [hh,hx,he]

theorem limit : ceiling d l z E < z*Scalar.beta d ∧ ceiling d l z E < 21/40 := by
  have := h.pos
  refine ⟨lt_of_le_of_lt (min_le_right _ _) ?_,lt_of_le_of_lt (min_le_left _ _) h.coarse_fee⟩
  by_cases hz : z = 1
  · exact h.mid_single hz
  · exact h.mid_many (by omega)

end Data

end Schrijver.Exterior
