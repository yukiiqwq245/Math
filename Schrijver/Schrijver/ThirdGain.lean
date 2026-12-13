import Schrijver.Third

/-! # A third deletion pays for a first deletion with a nonempty row -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {j : V} {m : Sys V} {r : ℕ} {x : ℝ}

variable {d : ℕ}
theorem Third.positive (h : Third G S v j d) (he : EvenDegrees G) (hp : Above G p) :
    beta (d-2) - 4/(9*(d:ℝ)) < gain G p S v := by
  let D := (↑(d-1:ℕ):ℝ)
  let N := (near G S v).erase j
  let T := ∑ i ∈ N, intensity G S v i
  have ht : 0 ≤ T := sum_nonneg (fun _ hi => intensity_nn (mem_erase.mp hi).2)
  have hd := h.least he
  have hd' : 3 ≤ D := by unfold D; exact_mod_cast (by omega : 3 ≤ d-1)
  obtain ⟨h0,h1,h2,h3⟩ := Deletion.third_params hd' ht (h.total he)
  have hl := h.lost
  have hq : D+1 = d := by unfold D; exact_mod_cast (by omega : d-1+1=d)
  have hq' : (size G S v:ℝ)+1=D := by unfold D; exact_mod_cast (by omega : size G S v+1=d-1)
  rw [hq] at h3
  have h4 := Open.pooled (c:=coeff G S) h.erasure (by omega : size G S v ≤ d-1) h2
    (fun _ hi => h.point hi)
  have h5 := h.special.log_loss he (hl.trans h.cap.symm) h0 h1
    (by rw [hq',mul_div_cancel₀ _ (by linarith : D ≠ 0)])
  have h6 := gain_lb hp h.member
  rw [h.cap,term,if_neg (by omega : size G S v ≠ d),← add_sum_erase _ _ h.main,
    coeff_full h.full] at h6
  have he' : Even d := by rw [← h.cap]; exact he v
  have h7 := beta_mono (nontrivial_deg he h.main) h.upper (he j) (prev_even hd he').2
  unfold T N D at *
  linarith only [h3,h4,h5,h6,h7]

theorem Third.recovers (h : Third G S v j d) (he : EvenDegrees G) (hp : Above G p) :
    alpha d-gap d < gain G p S v := by
  have hd := h.least he
  have he' : Even d := by rw [← h.cap]; exact he v
  linarith only [h.positive he hp,Deletion.third_total hd (tests hd he')]

end Schrijver.Loop
