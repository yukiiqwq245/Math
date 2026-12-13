import Schrijver.CoreRatio
import Schrijver.Prices

/-! # The complete graph price for a thin boundary -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Transfer Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
  {i j u v : V} {X Y Z D : Row V} {d m c : ℕ}


theorem table_pos (he : Even d) : 0 < (tournament (d+1):ℝ) := by
  obtain ⟨m,rfl⟩ := he
  exact_mod_cast (show 0 < tournament (m+m+1) from cyclic_lower m)

theorem table_price (he : Even d) (ht : T.card = d+1) :
    log (2^(pairsIn T) * (tournament (d+1):ℝ)) - log ((central d:ℝ)^(d+1)) =
      ((d:ℝ)+1)*price d := by
  have hn : 0 < (central d:ℝ) := by exact_mod_cast central_pos d
  have hh : Angle.H d = (central d:ℝ)/2^d := by
    rw [← Profile.h_val he]
    simp [Scalar.h,central]
  have hd : 2*(d/2) = d := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
  have hk : pairsIn T = d/2*(d+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [pairs_double,ht,Nat.add_sub_cancel,← mul_assoc,hd,mul_comm]
  rw [hk,price,logProb,hh,log_mul (by positivity) (table_pos he).ne',
    log_div (table_pos he).ne' (by positivity),log_div hn.ne' (by positivity),log_pow,
    log_pow,log_pow]
  have hx : 2*(↑(d/2:ℕ):ℝ) = d := by exact_mod_cast hd
  push_cast
  field_simp
  rw [← hx]
  ring

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem thin_cost (he : EvenDegrees G) (hm : 4 ≤ d)
    (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1) :
    log (F G S) - log (F G (S \ (B ∪ W))) ≤ ((d:ℝ)+1)*price d := by
  have ht := table_pos (h.toBlock.even he)
  have hn : 0 < (central d:ℝ) := by exact_mod_cast central_pos d
  have hh := Real.log_le_log (mul_pos (F_pos he _) (by positivity))
    (h.ratio_bound he hm hc hu)
  rw [log_mul (F_pos he _).ne' (by positivity),log_mul (F_pos he _).ne' (by positivity)] at hh
  rw [← table_price (h.toBlock.even he) h.order]
  linarith only [hh]

end TwinSet

end Schrijver.Loop
