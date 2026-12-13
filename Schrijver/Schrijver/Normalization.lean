import Schrijver.PairCount
import Schrijver.Mu

/-! # The normalization of the Eulerian orientation count -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

theorem count_scale (a : ℕ) :
    (count (2*a) : ℝ) = a.factorial * (2:ℝ)^a * Angle.H (2*a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,count_step,Angle.H_step,Nat.factorial_succ,pow_succ]
    push_cast
    rw [ih]
    field_simp

def scale (d : ℕ) := (2:ℝ)^(d/2)*Angle.H d

theorem scale_pos (d : ℕ) : 0 < scale d := mul_pos (by positivity) (Angle.H_pos d)

theorem count_eq {d : ℕ} (he : Even d) :
    (count d:ℝ) = (d/2).factorial*scale d := by
  obtain ⟨k,hk⟩ := he
  rw [scale,show d=2*k by omega,count_scale,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
    mul_assoc]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {X : Row V}

theorem system_scale (he : EvenDegrees G) :
    ((systems G).card:ℝ) = multiplicity G * ∏ i, scale (deg G i) := by
  rw [systems,Fintype.card_piFinset,Nat.cast_prod,multiplicity,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [all_card]
  exact count_eq (he i)

theorem formula (he : EvenDegrees G) :
    (epsilon G:ℝ) = F G univ * ∏ i, scale (deg G i) := by
  have hp := multiplicity_pos G
  have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => scale_pos _
  rw [F,double_count,system_scale he]
  field_simp

theorem log_formula (he : EvenDegrees G) :
    log (epsilon G) = log (F G univ) + ∑ i, log (scale (deg G i)) := by
  have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => scale_pos _
  rw [formula he,log_mul (F_pos he _).ne' hq.ne',log_prod (fun _ _ => (scale_pos _).ne')]

end Schrijver.Loop
