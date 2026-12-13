import Schrijver.BillMargin

/-! # Comparing the true tournament prices with the vertex charges -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Marginal
variable {k o : V} {a b t r : ℝ}


variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}

variable {N D E L : ℝ} {e : ℕ}

open Scalar


theorem tax_clique (hd : 20 ≤ d) (he : Even d) :
    logProb d - bar d ≤ taxGap ((d:ℝ)+1)/((d:ℝ)+1)^2 := by
  have hd' : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have hn : 21 ≤ (d:ℝ)+1 := by linarith
  have hp : 0 < (d:ℝ) := by linarith
  have hh := clique_upper he
  rw [price,potential,Profile.h_val he,sub_sub_sub_cancel_right] at hh
  have ha := (Profile.bounds (by omega : 16 ≤ d) he).AV
  have hl := log_le_log hp (le_add_of_nonneg_right (zero_le_one' ℝ))
  have h1 : (d:ℝ)*alpha d ≤ log ((d:ℝ)+1)/2-1/4 := by linarith only [hl,ha]
  have h2 : ((d:ℝ)+1)*alpha d ≤ taxGap ((d:ℝ)+1) := by
    have h3 : ((d:ℝ)+1)/(d:ℝ) ≤ 21/20 := by field_simp; linarith
    have h4 : 0 ≤ log ((d:ℝ)+1)/2-1/4 := by linarith only [log21_simple hn]
    refine le_trans (b:=((d:ℝ)+1)/(d:ℝ)*(log ((d:ℝ)+1)/2-1/4)) ?_
      (mul_le_mul_of_nonneg_right h3 h4)
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (d:ℝ)+1)]
  rw [le_div_iff₀ (by positivity)]
  linarith only [h2,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (d:ℝ)+1)]

theorem per_vertex_gain {b : ℕ} (hd : 20 ≤ d) (he : Even d) (hb : b ≤ d)
    (hh : Even b) (hc : 9*(d-b) ≤ 2*d) (hl : 2*((d:ℝ)+1) ≤ 3*L) :
    bill ((d:ℝ)+1) (d-b:ℕ) L + 27/100*(d-b:ℕ)/((d:ℝ)+1)^2 ≤ logProb b - logProb d := by
  by_cases hn : b = d
  · subst b
    simp [bill_zero]
  have hd' : 21 ≤ (d:ℝ)+1 := by exact_mod_cast (by omega : 21 ≤ d+1)
  have h2 : ((d-b:ℕ):ℝ) = 2 ∨ 4 ≤ ((d-b:ℕ):ℝ) := by
    obtain ⟨r,hr⟩ := he
    obtain ⟨s,hs⟩ := hh
    exact_mod_cast (by omega : d-b = 2 ∨ 4 ≤ d-b)
  have h3 : 9*((d-b:ℕ):ℝ) ≤ 2*(((d:ℝ)+1)-1) := by rw [add_sub_cancel_right]; exact_mod_cast hc
  have h4 := bill_margin hd' hl h2 h3
  rw [show (d:ℝ)+1-(d-b:ℕ) = b+1 by rw [Nat.cast_sub hb]; ring,
    ← Profile.bar_large (by omega : 12 < b),← Profile.bar_large (by omega : 12 < d),
    add_div] at h4
  linarith only [h4,tax_clique hd he,regular_tournament_bound hh]

end Schrijver.Circular
