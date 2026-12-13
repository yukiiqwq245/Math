import Schrijver.GapSum
import Schrijver.Delete
import Schrijver.WallisBound

/-! # Two elementary comparisons for the remaining binomial factors -/
noncomputable section
namespace Schrijver.Angle
open Real Finset
open scoped Classical

open Wallis Scalar
variable {d a t : ℕ}

theorem chi_mono (ha : 1 ≤ a) (hd : a ≤ d) : chi a ≤ chi d := by
  rcases hd.eq_or_lt with rfl | hx
  · exact le_rfl
  have hp : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hp' : 0 < (a:ℝ) := by linarith
  have hu : (a:ℝ)+1 ≤ d := by exact_mod_cast hx
  have hh := (wallis ha).2
  have hv := (wallis (by omega : 1 ≤ d)).1
  rw [err] at hh hv
  have he : 1/(24*(a:ℝ)^3)+1/(4*((a:ℝ)+1)) ≤ 1/(4*(a:ℝ)) := by
    field_simp
    linarith only [sq_nonneg ((a:ℝ)-1),hp]
  have hq : 1/(4*(d:ℝ)) ≤ 1/(4*((a:ℝ)+1)) := by gcongr
  linarith only [he,hq,hh,hv]

theorem upper_logH (ha : 1 ≤ a) (hd : a ≤ d) (ht : 2*d ≤ 3*a) :
    (d:ℝ)*(log (H a)-log (H d)) ≤ 5*((d:ℝ)-a)/8 := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hu : (a:ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 < (d:ℝ) := hp.trans_le hu
  have hx : 2*(d:ℝ) ≤ 3*a := by exact_mod_cast ht
  have hh := chi_mono ha hd
  simp only [chi] at hh
  have hm := Deletion.trapezoid ((one_le_div hp).mpr hu)
  rw [log_div hv.ne' hp.ne'] at hm
  calc
    _ ≤ (d:ℝ) * ((d/a-1/(d/a))/4) := by
      apply mul_le_mul_of_nonneg_left _ hv.le
      linarith only [hh,hm]
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]

theorem upper_loss (hd : 20 ≤ d) (ht : 3*t ≤ d) :
    (d:ℝ)*(log (H (d-t))-log (H d)) ≤ 5*(t:ℝ)/8 := by
  have hh := upper_logH (by omega : 1 ≤ d-t) (Nat.sub_le d t) (by omega)
  rwa [Nat.cast_sub (by omega : t ≤ d),sub_sub_cancel] at hh

theorem lower_logH (ha : 1 ≤ a) (hd : a ≤ d) (he : Even a) (he' : Even d) :
    ((d:ℝ)-a)/2 ≤ (d:ℝ)*(log (H a)-log (H d)) := by
  suffices hs : ∀ b, a ≤ b → b ≤ d → Even b →
      ((b:ℝ)-a)/2 ≤ (d:ℝ)*(log (H a)-log (H b)) from hs d hd le_rfl he'
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hu he''
    by_cases hl : a = b
    · simp [hl]
    have hs : a ≤ b-2 ∧ 4 ≤ b := by
      obtain ⟨m,hm⟩ := he
      obtain ⟨j,hj⟩ := he''
      omega
    have ht := ih (b-2) (by omega) hs.1 (by omega) (prev_even (by omega : 4 ≤ b) he'').2
    obtain ⟨u,rfl⟩ : ∃ u, b = u+2 := ⟨b-2,by omega⟩
    rw [Nat.add_sub_cancel] at ht
    rw [H_step,log_mul (by positivity) (H_pos _).ne',log_div (by positivity) (by positivity)]
    push_cast
    have hg := (div_le_iff₀ (by positivity : 0 < (u:ℝ)+2)).mp
      (Est.support (by positivity : 0 < (u:ℝ)+2) (by positivity : 0 < (u:ℝ)+1))
    have hz : (u:ℝ)+2 ≤ d := by exact_mod_cast hu
    have h0 : log ((u:ℝ)+1) ≤ log (u+2:ℝ) := log_le_log (by positivity) (by linarith)
    linarith only [ht,hg,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h0)]

end Schrijver.Angle
