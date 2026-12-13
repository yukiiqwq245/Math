import Schrijver.Trial

/-! # A pointwise bound valid even when an angle pair is large -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {c t : ℝ}

theorem excess_sum (hl : 0 ≤ c) (hc : c ≤ 1) (hx : ∀ i ∈ S, x i ∈ interval)
    (h : regularAngles S x) :
    choices V * total c S x ≤ ∑ σ : V → Bool, excess c S (pm σ x) := by
  have hn := sum_le_sum (s:=S) fun i hi => node_log hl hc (hx i hi)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hn
  simp only [excess,pm_cos,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,sum_sign_sq,total]
  change choices V * _ ≤ choices V * _ - _ + _
  linarith only [mul_le_mul_of_nonneg_left hn (choices_pos V).le,pair_log_bound h]

theorem tangent (t s : ℝ) : exp t * (1+s-t) ≤ exp s := by
  rw [show 1+s-t = (s-t)+1 by ring]
  exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos t).le).trans_eq
    (by rw [← exp_add]; ring_nf)


theorem sign_tangent (hl : 1/2 ≤ c) (hc : c ≤ 1) (ht : 0 ≤ t)
    (hx : ∀ i ∈ S, x i ∈ interval) :
    choices V * (trial S x * exp t * (1 + total c S x - t)) ≤
      ∑ σ : V → Bool, localMass ⊤ c S (pm σ x) := by
  by_cases h : regularAngles S x
  · have hd := excess_sum (by linarith : 0 ≤ c) hc hx h
    have hp := (mul_pos (trial_pos hx) (exp_pos t)).le
    calc
      _ ≤ ∑ σ : V → Bool, trial S x * exp t * (1 + excess c S (pm σ x) - t) := by
        rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
          nsmul_eq_mul,nsmul_eq_mul]
        unfold choices at *
        linarith only [mul_le_mul_of_nonneg_left hd hp]
      _ ≤ _ := by
        refine sum_le_sum fun σ _ => ?_
        rw [mass_trial _ (fun i hi => pm_mem (hx i hi) σ) (regular_pm h σ),trial_pm,mul_assoc]
        exact mul_le_mul_of_nonneg_left (tangent _ _) (trial_pos hx).le
  · unfold regularAngles at h
    push Not at h
    obtain ⟨i,hi,j,hj,hn,hb⟩ := h
    have ht' : 1 + total c S x - t ≤ 0 := by linarith only [ht,bad_total hl hb.le hx hi hj hn]
    exact (mul_nonpos_of_nonneg_of_nonpos (choices_pos V).le
       (mul_nonpos_of_nonneg_of_nonpos (mul_pos (trial_pos hx) (exp_pos t)).le ht')).trans
      (sum_nonneg (fun _ _ => mass_nonneg _ _ _ _))

end Schrijver.Circular
