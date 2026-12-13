import Schrijver.Amplitude

/-! # The square-root form of the vertex deletion inequality -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {v : V} {m : Sys V} {x : ℝ}

def integrand (G : SimpleGraph V) (S : Finset V) (v : V) (g : V → ℝ → ℝ) (x : ℝ) :=
  sin x^(deg G v-size G S v) * ∏ i ∈ near G S v, g i x

theorem terminal_le (hm : m ∈ systems G) (S : Finset V) (v : V) (hx : x ∈ Set.Ioo 0 π) :
    terminalFn G S v m x ≤ sin x^(deg G v-size G S v) *
      ∏ i ∈ near G S v, amp G S v i x (m i) := by
  have hp := sin_pos_of_mem_Ioo hx
  rw [terms_eq _ _ _ _ hx]
  refine (mul_le_mul_of_nonneg_left (terminal_bound hm S v (slope_nn hx))
    (pow_nonneg hp.le _)).trans_eq ?_
  simp only [amp]
  rw [prod_mul_distrib,prod_const,← mul_assoc,← pow_add,show (near G S v).card=size G S v from rfl,
    Nat.sub_add_cancel (size_le G S v)]

theorem kernel_bound (he : EvenDegrees G) {g : V → ℝ → ℝ}
    (hc : ∀ i ∈ near G S v, Continuous (g i))
    (hb : ∀ Y, Allowed G (S.erase v) Y → ∀ i ∈ near G S v, ∀ x ∈ Set.Ioo 0 π,
      ∑ p ∈ keep (nbr G i) (Y i), amp G S v i x p ≤
        (keep (nbr G i) (Y i)).card * g i x) :
    Angle.H (deg G v)*F G S ≤ F G (S.erase v)*Angle.mean (integrand G S v g) := by
  refine integrate he (Continuous.mul (by fun_prop) (continuous_finsetProd _ hc)) ?_
  intro Y hy x hx
  have hv := mem_codes.mp hy
  have hp := sin_pos_of_mem_Ioo hx
  let c := sin x^(deg G v-size G S v)
  calc
    _ ≤ ∑ m ∈ used G Y, c*∏ i ∈ near G S v, amp G S v i x (m i) :=
      sum_le_sum (fun m hm => terminal_le (mem_used.mp hm).1 S v hx)
    _ = c*∑ m ∈ used G Y, ∏ i ∈ near G S v, amp G S v i x (m i) := by rw [mul_sum]
    _ ≤ c*((used G Y).card*∏ i ∈ near G S v, g i x) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
      exact product_sum _ (fun i => keep (nbr G i) (Y i)) (fun i => amp G S v i x)
        (fun i => g i x) (fun i _ p _ => amp_nn _ _ _ _ hx p) (fun i hi => hb Y hv i hi x hx)
    _ = _ := by rw [integrand]; exact mul_left_comm _ _ _

theorem basic (he : EvenDegrees G) (S : Finset V) (v : V) :
    Angle.H (deg G v)*F G S ≤ F G (S.erase v)*
      Angle.mean (integrand G S v (fun i => Angle.rad (intensity G S v i))) :=
  kernel_bound he (fun _ _ => Angle.rad_cont _) (fun _ hy _ hi _ hx => average_amp hy hi hx)

end Schrijver.Loop
