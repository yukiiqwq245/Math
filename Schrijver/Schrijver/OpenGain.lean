import Schrijver.Individual

/-! # Removing an open vertex of maximum ordinary degree -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

theorem cost_near (he : EvenDegrees G) (S : Finset V) (v : V) :
    cost G S v ≤ ∑ i ∈ near G S v, individual G S v i := by
  by_cases hn : (near G S v).Nonempty
  · have h1 := cost_subset he (Subset.refl (near G S v)) (fun _ hi hn' => (hn' hi).elim) hn
    have h2 : (0:ℝ) < size G S v := by exact_mod_cast card_pos.mpr hn
    have h3 : deg G v - size G S v + (near G S v).card = deg G v :=
      Nat.sub_add_cancel (size_le _ _ _)
    rw [h3] at h1
    have hh (i) (hi : i ∈ near G S v) : individual G S v i =
        (log (angular (deg G v) (size G S v) (intensity G S v i))-log (H (deg G v))) /
          size G S v := by
      rw [individual,log_div (angular_pos (size_le _ _ _) (intensity_nn hi)).ne' (H_pos _).ne']
    rw [sum_congr rfl hh, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul,sub_div]
    rw [show (near G S v).card = size G S v from rfl] at *
    rw [mul_div_cancel_left₀ _ h2.ne']
    linarith only [h1]
  · have h1 := not_nonempty_iff_eq_empty.mp hn
    have ht := cost_le he (basic_subset (G:=G) (S:=S) (v:=v) (N:=∅) he
      (empty_subset _) (fun i hi => by simp [h1] at hi))
    simp only [size,h1,card_empty,Nat.sub_zero,prod_empty,mul_one] at ht
    rw [h1,sum_empty]
    change cost G S v + log (H (deg G v)) ≤ log (H (deg G v)) at ht
    linarith only [ht]

theorem open_gain (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S)
    (ho : ¬Full G S v) (hd : ∀ i ∈ near G S v, size G S i ≤ size G S v) :
    0 ≤ gain G p S v ∧ (2 ≤ size G S v → 0 < gain G p S v) := by
  let t := term potential (deg G v) (size G S v)
  let f := fun i => t/size G S v + coeff G S i
  have hs : (∑ i ∈ near G S v, f i) = t + ∑ i ∈ near G S v, coeff G S i := by
    by_cases hn : size G S v = 0
    · have hz : t = 0 := by
        have hm : size G S v ≠ deg G v := ho
        unfold t
        rw [term,if_neg hm,hn]
        simp only [Open.pot,Open.tot,range_zero,sum_empty,zero_div]
      simp [f,hz]
    · have hp' : (size G S v:ℝ) ≠ 0 := by exact_mod_cast hn
      simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,
        show (near G S v).card = size G S v from rfl, mul_div_cancel₀ _ hp']
  have h1 : (∑ i ∈ near G S v, f i) - cost G S v ≤ gain G p S v := by
    rw [hs]
    exact gain_lb hp hv
  have h2 := cost_near he S v
  constructor
  · have h3 := sum_le_sum (s:=near G S v) (f:=individual G S v) (g:=f)
      (fun i hi => (open_single_bound he ho hi (hd i hi)).1)
    linarith only [h1,h2,h3]
  · intro hn
    have h3 := sum_lt_sum_of_nonempty (f:=individual G S v) (g:=f)
      (show (near G S v).Nonempty from card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hn))
      (fun i hi => (open_single_bound he ho hi (hd i hi)).2 hn)
    linarith only [h1,h2,h3]

end Schrijver.Loop
