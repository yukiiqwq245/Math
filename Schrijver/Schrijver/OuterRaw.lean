import Schrijver.OuterTest
import Schrijver.OuterFirst
import Schrijver.HControl
import Schrijver.EntryGain

/-! # Charging the exterior and the next clique vertex -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}


variable {a t : ℕ}

theorem bar_difference (ha : 6 ≤ a) (hd : a ≤ d) (he : Even a) (he' : Even d) :
    ((d:ℝ)-a)*(1/2+(log d-153/100)/d) ≤ (d:ℝ)*(bar a-bar d) := by
  have hh := total_price ha he hd he'
  rw [potential,potential,Profile.h_val he,Profile.h_val he'] at hh
  have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1 := lower_logH (by omega : 1 ≤ a) hd he he'
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add ((d:ℝ)-a),← mul_div_assoc _ _ (d:ℝ),mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [hh,mul_le_mul_of_nonneg_left h1 hp.le]

theorem outer_initial (he : EvenDegrees G) (hp : Above G p)
    (hv : v ∈ S) (hf : Full G S v) (hd : 20 ≤ d) (he' : Even d)
    (ha : 6 ≤ deg G v) (ht : 3*(opened G S v).card ≤ d)
    (hb : ∀ i ∈ S, size G S i ≤ d) :
    -(d:ℝ)*alpha d + ((d:ℝ)-deg G v)*(1/2+(log d-153/100)/d-d*beta d) ≤
      d*gain G p S v := by
  have h0 := full_half he hp hv hf (by omega : 18 ≤ d) he' ht hb
  have h1 := bar_difference ha (le_trans (le_of_eq (Eq.symm hf)) (hb _ hv)) (he v) he'
  rw [alpha]
  linarith only [h1,mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℝ) d)]

theorem Stage.outer (h : Stage G S v d t) (he : EvenDegrees G)
    (hp : Above G p) (hd : 20 ≤ d) (ht : 3*t ≤ d) :
    t*(d*beta d+d*gap d-1) ≤ d*gain G p S v := by
  have hh := h.raw he hp (by omega)
  have h1 := upper_loss hd ht
  have h2 : (d:ℝ)*smallR d ≤ 3/8 := by
    linarith only [(Profile.r_bounds (by omega : 18 ≤ d)).2]
  rw [gap]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d),
    h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) t)]

end Schrijver.Loop
