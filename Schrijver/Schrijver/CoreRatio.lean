import Schrijver.CoreBalance

/-! # Cancellation in the normalized block bound -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Transfer Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S B W T : Finset V}
  {i j u v : V} {X Y Z D : Row V} {d m c : ℕ}

namespace TwinSet
variable (h : TwinSet G S B W d)
include h

theorem ratio_bound (he : EvenDegrees G) (hm : 4 ≤ d)
    (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1) :
    F G S * (central d:ℝ)^(d+1) ≤
      F G (S \ (B ∪ W)) * (2^(pairsIn (B ∪ W)) * tournament (d+1)) := by
  let R := S \ (B ∪ W)
  let p := (2:ℝ)^((c-B.card)*W.card)
  have hh : 0 < (central c:ℝ) := by exact_mod_cast central_pos c
  have hp : 0 < p := pow_pos (by norm_num) _
  have hn := norm_pos G R
  have hx : (2:ℝ)^(edges G S) * 2^(edges G W) * 2^(pairsIn W) =
      2^(edges G R)*2^(pairsIn (B ∪ W))*p := by
    rw [← pow_add,← pow_add,h.powers he hc,pow_add,pow_add]
  apply (mul_le_mul_iff_of_pos_left (show 0 < p * norm G R * (central c:ℝ)^W.card by
    positivity)).mp
  calc
    _ = (2:ℝ)^(edges G S) *
        (p * (central d:ℝ)^W.card * (states G S).card) := by
      rw [← h.total,pow_add]
      rw [show (2:ℝ)^(edges G S) * (p * (central d:ℝ)^W.card * (states G S).card) =
        (p * (central d:ℝ)^W.card) * (2^(edges G S) * (states G S).card) by ring,
        state_identity he,h.norm_out hc]
      dsimp only [R]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.all_slices he hm hc hu) (by positivity)
    _ = ((2:ℝ)^(edges G S) * 2^(edges G W) * 2^(pairsIn W)) *
        ((states G R).card * (central c:ℝ)^W.card * tournament (d+1)) := by
      dsimp only [R]
      ring
    _ = p * norm G R * (central c:ℝ)^W.card *
        (F G R * (2^(pairsIn (B ∪ W)) * tournament (d+1))) := by
      rw [hx]
      have hn' := state_identity he R
      linear_combination p * 2^(pairsIn (B ∪ W)) * (central c:ℝ)^W.card *
        (tournament (d+1):ℝ) * hn'

end TwinSet

end Schrijver.Loop
