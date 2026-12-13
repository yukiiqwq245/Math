import Schrijver.SpecialIntegral
import Schrijver.RadialMean

/-! # The effective angular parameter for a third deletion -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : Sys V} {r : ℕ} {x : ℝ}

theorem Special.comparison (h : Special G S v j r) (he : EvenDegrees G)
    (ho : size G S v < deg G v) (hx : 0 ≤ x)
    (hx' : 2*rho r + ∑ i ∈ (near G S v).erase j, intensity G S v i =
      ((size G S v:ℝ)+1)*x) :
    cost G S v + log (H (deg G v)) ≤ log (angular (deg G v) (size G S v+1) x) := by
  let N := (near G S v).erase j
  have hh : N.card+2 = size G S v+1 := by
    have hc : N.card = size G S v-1 := card_erase_of_mem h.member
    have hn : 0 < size G S v := card_pos.mpr ⟨j,h.member⟩
    omega
  have hs := h.integral he ho
  have hl := radial_integral (N:=N) (d:=deg G v) hx (rho_nn h.positive)
    (z:=intensity G S v) (fun i hi => intensity_nn (mem_erase.mp hi).2)
    (by rw [show (N.card:ℝ)+2 = size G S v+1 by exact_mod_cast hh]; exact hx')
  rw [hh,← Nat.sub_sub] at hl
  exact cost_le he (hs.trans (mul_le_mul_of_nonneg_left hl (F_pos he _).le))

theorem Special.log_loss (h : Special G S v j 3) (he : EvenDegrees G)
    (ho : size G S v + 2 = deg G v) (hx : 0 ≤ x) (hu : x < 1)
    (hx' : 5/9 + ∑ i ∈ (near G S v).erase j, intensity G S v i =
      ((size G S v:ℝ)+1)*x) : cost G S v ≤ Open.G x := by
  have h1 := h.comparison he (by omega) hx (by rw [show 2*rho 3 = 5/9 by norm_num [rho]]; exact hx')
  have h2 : 0 < (size G S v:ℝ)+1 := by positivity
  have h3 := (log_bound (by omega : 1 ≤ size G S v+1) (by omega : size G S v+1 < deg G v)
    hx hu).1
  rw [log_div (angular_pos (by omega) hx).ne' (H_pos _).ne',Nat.cast_succ,
    show (deg G v:ℝ)-1 = size G S v + 1 by rw [← ho]; push_cast; ring,
    mul_div_cancel_left₀ _ h2.ne'] at h3
  linarith only [h1,h3]

end Schrijver.Loop
