import Schrijver.TailClique
import Schrijver.SharpReduction

/-! # The regular tournament estimate at every even degree -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

open Schrijver.Scalar (logProb bar)

theorem signed_pos (he : EvenDegrees G) : 0 < signed G := by
  rw [signed_formula he]
  exact mul_pos (prod_pos (fun _ _ => Angle.H_pos _)) (F_pos he _)

theorem signed_log (he : EvenDegrees G) :
    log (signed G) = (∑ i, log (Angle.H (deg G i))) + log (F G univ) := by
  rw [signed_formula he,log_mul (prod_pos (fun _ _ => Angle.H_pos _)).ne'
    (F_pos he _).ne',Real.log_prod (fun _ _ => (Angle.H_pos _).ne')]

theorem clique_log (hd : Even d) :
    log (signed (K (d+1))) = ((d:ℝ)+1)*logProb d := by
  have he : EvenDegrees (K (d+1)) := fun i => by rw [deg_K,Nat.add_sub_cancel]; exact hd
  rw [signed_log he,clique_value hd,price]
  simp only [deg_K,Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  ring

def allowance (r : ℝ) := -1/2+1/(8*r)

theorem allowance_half {r : ℝ} (hp : 0 < r) : 1/2 ≤ exp (allowance r) := by
  refine le_trans ?_ (add_one_le_exp _)
  unfold allowance
  linarith only [show 0 < 1/(8*r) by positivity]

theorem reserve_covers {r : ℝ} (hp : 0 < r) :
    exp (allowance r) + 3/(100*r^2) ≤ exp (reserve r) := by
  rw [show reserve r = allowance r + 4/(5*r^2) by unfold reserve allowance; ring,exp_add]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (4/(5*r^2))) (exp_pos (allowance r)).le
  refine le_trans ?_ hh
  have h := allowance_half hp
  field_simp
  linarith only [h]

theorem signed_clique_lower (he : EvenDegrees (⊤ : SimpleGraph V)) (hs : 21 ≤ Fintype.card V) :
    scale (Fintype.card V) * exp (allowance (Fintype.card V)) ≤ signed (⊤ : SimpleGraph V) := by
  have hm : 21 ≤ (univ:Finset V).card := by rwa [card_univ]
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (univ:Finset V).card)
  have hh := (J_lower hi hm).trans (signed_estimate he i)
  have hu := outside_clique hi hm
  rw [card_univ] at hh hu
  have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  linarith only [hh,hu,mul_le_mul_of_nonneg_left (reserve_covers hp) (scale_pos (Fintype.card V)).le]

theorem bar_value (hd : 20 ≤ d) :
    ((d:ℝ)+1)*bar d = baseLog (d+1) + allowance (d+1) := by
  simp only [bar,if_neg (by omega : ¬d ≤ 12),baseLog,allowance,Wallis.C]
  field_simp
  ring

theorem enough_large (d : ℕ) (hd : 20 ≤ d) (he : Even d) : Enough d := by
  have hh : EvenDegrees (K (d+1)) := fun i => by rw [deg_K,Nat.add_sub_cancel]; exact he
  have hu : scale (Fintype.card (Fin (d+1))) * exp (allowance (Fintype.card (Fin (d+1)))) ≤
      signed (K (d+1)) := signed_clique_lower hh (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,scale,← exp_add,← bar_value hd] at hu
  have hp := log_le_log (exp_pos _) hu
  rw [log_exp,clique_log he] at hp
  exact le_of_mul_le_mul_left hp (by positivity)

theorem enough_even (he : Even d) : Enough d := by
  by_cases hd : 20 ≤ d
  · exact enough_large _ hd he
  obtain ⟨m,hm⟩ := he
  exact enough_upto18 ⟨m,hm⟩ (by omega)

end Schrijver.Circular
