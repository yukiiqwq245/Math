import Schrijver.MatchingCount
import Schrijver.Angles

/-! # The angular representation of the pairing coefficients -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

def mu (d k : ℕ) : ℝ := count k * (count (d-k):ℝ) / count d

theorem mu_zero {d : ℕ} (he : Even d) : mu d 0 = 1 := by
  have hp : 0 < (count d:ℝ) := by exact_mod_cast count_pos.mpr he
  simp [mu,hp.ne']

theorem mu_nn (d k : ℕ) : 0 ≤ mu d k := by unfold mu; positivity

theorem mu_step (p j : ℕ) :
    ((p:ℝ)+1)*mu (p+2*(j+1)) (2*(j+1)) =
      (2*(j:ℝ)+1)*mu (p+2+2*j) (2*j) := by
  unfold mu
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,count_step p,Nat.mul_succ,count_step (2*j),
    show p+(2*j+2) = p+2+2*j by omega]
  push_cast
  ring

theorem mu_angular {d j : ℕ} (he : Even d) (hj : 2*j ≤ d) :
    Angle.H d * mu d (2*j) = Angle.mixed (d-2*j) j := by
  induction j generalizing d with
  | zero => simp [mu_zero he]
  | succ j ih =>
    let a := d-2*(j+1)
    have ha : d = a+2*(j+1) := by dsimp [a]; omega
    have hb : d = a+2+2*j := by omega
    have h := ih he (by omega)
    rw [show d-2*j = a+2 by omega] at h
    have hh := mu_step a j
    rw [← ha,← hb] at hh
    apply mul_left_cancel₀ (by positivity : (a:ℝ)+1 ≠ 0)
    change _ = ((a:ℝ)+1)*Angle.mixed a (j+1)
    rw [Angle.mixed_step]
    linear_combination Angle.H d * hh + (2*(j:ℝ)+1)*h

theorem mu_integral {d k : ℕ} (he : Even d) (hk : Even k) (h : k ≤ d) :
    Angle.H d * mu d k = Angle.mean (fun x => sin x^(d-k)*|cos x|^k) := by
  obtain ⟨j,hj⟩ := hk
  have heq : k = 2*j := by omega
  rw [heq] at h ⊢
  rw [mu_angular he h]
  unfold Angle.mixed
  congr 1
  ext x
  rw [pow_mul (cos x),pow_mul |cos x|,sq_abs]

variable {V : Type} [Fintype V] {A S : Finset V}

theorem keep_mu (he : Even S.card) (ha : A ⊆ S) :
    ((keep S A).card:ℝ) = (all S).card * mu S.card A.card := by
  have hp : 0 < (count S.card:ℝ) := by exact_mod_cast count_pos.mpr he
  rw [keep_count ha,all_card,mu,mul_div_cancel₀ _ hp.ne',Nat.cast_mul]

end Schrijver.Port
