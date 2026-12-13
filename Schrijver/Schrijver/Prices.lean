import Schrijver.Descent

/-! # Passing between the loop partition sum and Schrijver's orientation target -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

def price (d : ℕ) := logProb d - log (H d)
def Enough (d : ℕ) := bar d ≤ logProb d

theorem enough_low {d : ℕ} (hd : d ≤ 12) : Enough d := by
  simp [Enough,bar,hd]

theorem price_above {d : ℕ} (he : Even d) (h : Enough d) : potential d ≤ price d := by
  rw [potential,Profile.h_val he,price]
  exact sub_le_sub h le_rfl
     
theorem scale_log (d : ℕ) :
    log (scale d) = (↑(d/2:ℕ):ℝ)*log 2 + log (H d) := by
  rw [scale,log_mul (by positivity) (H_pos d).ne',Real.log_pow]

theorem factor_log {d : ℕ} (he : Even d) : log (factor d) = price d + log (scale d) := by
  have ht : 0 < (tournament (d+1):ℝ) := by
    obtain ⟨m,rfl⟩ := he
    exact_mod_cast (show 0 < tournament (m+m+1) from cyclic_lower m)
  rw [factor,log_rpow ht,price,logProb,scale_log,log_div ht.ne' (by positivity),log_pow,
    Nat.cast_mul,Nat.cast_succ]
  field_simp
  ring

theorem eps_pos (he : EvenDegrees G) : 0 < (epsilon G:ℝ) := by
  rw [formula he]
  exact mul_pos (F_pos he _) (prod_pos fun _ _ => scale_pos _)

theorem budget_univ (G : SimpleGraph V) (p : ℕ → ℝ) :
    budget G p univ = ∑ i, p (deg G i) := by
  apply sum_congr rfl
  intro i _
  rw [term,if_pos (show size G univ i = deg G i from full_univ _ _)]

theorem slack_formula (he : EvenDegrees G) :
    slack G price univ = log (target G) - log (epsilon G) := by
  rw [slack,budget_univ,log_formula he,target,log_prod (fun i _ => (factor_pos (he i)).ne')]
  rw [sum_congr rfl (fun i _ => factor_log (he i)),sum_add_distrib]
  ring

theorem sharp_of_strict (he : EvenDegrees G) (hn : ¬CliqueComponents G)
    (h : 0 < slack G price univ) : Sharp G := by
  rw [slack_formula he] at h
  have hs := (Real.log_lt_log_iff (eps_pos he) (target_pos he)).mp (sub_pos.mp h)
  exact ⟨hs.le,iff_of_false hs.ne hn⟩

theorem proxy_bound (he : EvenDegrees G) (h : 0 < slack G potential univ) :
    log (epsilon G) < ∑ i, ((↑(deg G i/2:ℕ):ℝ)*log 2+bar (deg G i)) := by
  rw [slack,budget_univ] at h
  rw [log_formula he]
  refine lt_of_lt_of_eq (add_lt_add_left (sub_pos.mp h) _) ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [potential,Profile.h_val (he i),scale_log]
  ring

end Schrijver.Loop
