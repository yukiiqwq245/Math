import Schrijver.ClosureCost

/-! # Uniform control of loops and of the closing event -/
noncomputable section
namespace Schrijver.Exterior
open Real Finset Scalar Loop Network Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {i j v : V} {d l z E : ℕ} {J R : Finset (V × V)}
  {p : V × V → V × V}

namespace Data
variable (h : Data d l z E)
include h

theorem gap_range : 0 ≤ gapFee l z ∧ gapFee l z*E/2 ≤ 1/2 := by
  have hl : 1 ≤ l := by have := h.width; omega
  have hl' : (E:ℝ) ≤ l := by
    exact_mod_cast (by have := h.cut; have := h.width; omega : E ≤ l)
  have ht : (1/((l:ℝ)+1))*E ≤ 1 := by
    rw [one_div,← div_eq_inv_mul,div_le_one (by positivity)]
    linarith only [hl']
  exact ⟨sub_nonneg.mpr (cap_gap hl z),by
    rw [gapFee,capLoop]
    linarith only [ht,mul_nonneg (cap_nonneg l z) (Nat.cast_nonneg (α:=ℝ) E)]⟩

theorem gap_upper {L : ℕ} (hL : L ≤ E) :
    plain d l z E + L * gapFee l z / 2 ≤ alpha d + E*capLoop l/2 := by
  have ht : 0 < log (d:ℝ)-153/100 :=
    by linarith only [(range16 (by exact_mod_cast h.large : 16 ≤ (d:ℝ))).1]
  have hv : 0 ≤ (log (d:ℝ)-153/100)*E/(d:ℝ)^2 := by positivity
  have hw := mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ E by exact_mod_cast hL) h.gap_range.1
  rw [gapFee] at hw
  rw [plain,gapFee]
  linarith only [hv,hw]

theorem gap_exp {L : ℕ} (hL : L ≤ E) :
    exp ((L:ℝ)*gapFee l z/2) ≤ 1+13/20*gapFee l z*L := by
  obtain ⟨hn,hu⟩ := h.gap_range
  have hx : (L:ℝ)*gapFee l z/2 ≤ 1/2 := by
    linarith only [hu,mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ E by exact_mod_cast hL) hn]
  linarith only [linear_exp (by positivity) hx]

theorem strict_discount {f o : ℕ} (ht : z = f+o) :
    (1+decay^o)/2 * exp (ceiling d l z E) < exp (f*Scalar.beta d) := by
  rw [← div_lt_one (exp_pos _),mul_div_assoc,← exp_sub]
  apply dec_final
  · have hq : (z:ℝ) = (f:ℝ)+o := by exact_mod_cast ht
    have hh := h.limit.1
    rw [hq] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left h.max_beta.le (Nat.cast_nonneg (α:=ℝ) o)]
  · have hb := (Scalar.sign (by have := h.large; omega : 2 ≤ d) h.even).2.le
    linarith only [h.limit.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) f) hb]

end Data

end Schrijver.Exterior
