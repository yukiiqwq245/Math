import Schrijver.Special

/-! # A singleton among groups of any common size -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : Sys V} {r : ℕ} {x : ℝ}

namespace Special
variable (h : Special G S v j r)
include h

theorem angle (hm : m ∈ systems G) (ho : size G S v < deg G v) (hx : x ∈ Set.Ioo 0 π) :
    terminalFn G S v m x ≤ sin x^(deg G v - size G S v - 1) * rad (rho r) x ^ 2 *
      ∏ i ∈ (near G S v).erase j, amp G S v i x (m i) := by
  have hp := sin_pos_of_mem_Ioo hx
  have hz := rho_nn h.positive
  have hh : rad (rho r) x ^ 2 = sin x^2*(1+rho r*slope x^2) := by
    rw [rad,sq_sqrt (by positivity),slope,div_pow,sq_abs]
    field_simp
  have hn : 0 < size G S v := card_pos.mpr ⟨j,h.member⟩
  have hc : ((near G S v).erase j).card = size G S v-1 := card_erase_of_mem h.member
  rw [terms_eq _ _ _ _ hx]
  refine (mul_le_mul_of_nonneg_left (h.mass_limit hm (slope_nn hx)) (pow_nonneg hp.le _)).trans_eq ?_
  simp only [amp,prod_mul_distrib,prod_const,hc,hh]
  rw [show sin x^(deg G v) =
      sin x^(deg G v-size G S v-1)*sin x^2*sin x^(size G S v-1) by
    rw [← pow_add,← pow_add,show deg G v-size G S v-1+2+(size G S v-1) = deg G v by omega]]
  ring

theorem integral (he : EvenDegrees G) (ho : size G S v < deg G v) :
    H (deg G v)*F G S ≤ F G (S.erase v)*
      mean (fun x => sin x^(deg G v - size G S v - 1) * rad (rho r) x ^ 2 *
        ∏ i ∈ (near G S v).erase j, rad (intensity G S v i) x) := by
  refine integrate he (Continuous.mul
    ((by fun_prop : Continuous (fun x => sin x^(deg G v-size G S v-1))).mul
      ((rad_cont _).pow 2)) (continuous_finsetProd _ (fun _ _ => rad_cont _))) ?_
  intro Y hy x hx
  have hh := mem_codes.mp hy
  have hp := sin_pos_of_mem_Ioo hx
  let c := sin x^(deg G v - size G S v - 1) * rad (rho r) x ^ 2
  calc
    _ ≤ ∑ m ∈ used G Y, c*∏ i ∈ (near G S v).erase j, amp G S v i x (m i) :=
      sum_le_sum (fun m hm => h.angle (mem_used.mp hm).1 ho hx)
    _ = c*∑ m ∈ used G Y, ∏ i ∈ (near G S v).erase j, amp G S v i x (m i) := by rw [mul_sum]
    _ ≤ c*((used G Y).card*∏ i ∈ (near G S v).erase j, rad (intensity G S v i) x) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
      exact product_sum _ (fun i => keep (nbr G i) (Y i)) (fun i => amp G S v i x)
        (fun i => rad (intensity G S v i) x) (fun i _ p _ => amp_nn _ _ _ _ hx p)
        (fun i hi => average_amp hh (mem_erase.mp hi).2 hx)
    _ = _ := mul_left_comm _ _ _

end Special

end Schrijver.Loop
