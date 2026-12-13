import Schrijver.Cost

/-! # Jensen with an additional zero term -/
noncomputable section
namespace Schrijver.Open
open Real Finset
open scoped Classical

variable {ι : Type} {N : Finset ι} {z c : ι → ℝ} {n D y P : ℝ}

theorem extra_zero (hn : (N.card:ℝ)+1=n) (hy : y<1) (hp : 0 ≤ P)
    (he : ∑ i ∈ N, z i = n*y)
    (hz : ∀ i ∈ N, z i < 1) (hc : ∀ i ∈ N, G (z i) ≤ P+n*c i) :
    G y ≤ P + ∑ i ∈ N, c i := by
  have h0 := support zero_lt_one hy
  rw [G_zero,zero_sub] at h0
  have h1 (i) (hi : i ∈ N) :
      (z i-y)/(1-y) ≤ 2*(P+n*c i-G y) :=
    (support (hz i hi) hy).trans (by linarith only [hc i hi])
  have h2 := sum_le_sum h1
  rw [← sum_div,sum_sub_distrib,he,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
    sum_add_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,← mul_sum,
    show (N.card:ℝ) = n-1 by linarith only [hn],show n*y-(n-1)*y = y by ring] at h2
  have h3 : 0 < n := by rw [← hn]; positivity
  rw [neg_div] at h0
  apply le_of_mul_le_mul_left _ h3
  linarith only [h2,h0,hp]

theorem pooled {k L : ℕ} (hn : N.card+1 = k) (hd : k ≤ L)
    (hy : (∑ i ∈ N, z i)/L < 1)
    (hc : ∀ i ∈ N, k * z i / (L:ℝ) < 1 ∧
      G (k*z i/(L:ℝ))/k ≤ pot L k/k + c i) :
    G ((∑ i ∈ N, z i)/L) ≤ pot L k + ∑ i ∈ N, c i := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine extra_zero (N:=N) (n:=k) (z:=fun i => k*z i/L) (by exact_mod_cast hn) hy
    (pot_nonneg (by exact_mod_cast hd)) ?_ (fun i hi => (hc i hi).1) ?_
  · rw [← sum_div,← mul_sum,mul_div_assoc]
  · intro i hi
    have hh := (div_le_iff₀ hp).mp (hc i hi).2
    rwa [add_mul,div_mul_cancel₀ _ hp.ne',mul_comm (c i)] at hh

end Schrijver.Open
