import Schrijver.CoreSlices

/-! # Counting all compatible boundary data -/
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

theorem aggregate :
    (∑ p ∈ states G (S \ (B ∪ W)) ×ˢ directed (inducedOn G W),
      ((slice G S B W p).card:ℝ)) = (states G S).card := by
  have hh := sum_fiberwise_of_maps_to (s:=states G S)
    (t:=states G (S \ (B ∪ W)) ×ˢ directed (inducedOn G W)) (g:=boundary G S B W)
    (fun _ hv => h.boundary_valid hv) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh

theorem all_slices (he : EvenDegrees G) (hm : 4 ≤ d)
    (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1) :
    (2:ℝ)^((c-B.card)*W.card) * (central d:ℝ)^W.card * (states G S).card ≤
      (states G (S \ (B ∪ W))).card * (2:ℝ)^(edges G W) *
        (2^(pairsIn W) * (central c:ℝ)^W.card * tournament (d+1)) := by
  rw [← h.aggregate,mul_sum]
  refine (sum_le_sum (fun p _ => h.small_slice he hm hc hu p)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (by positivity)
  exact_mod_cast dir_only G W

end TwinSet

end Schrijver.Loop
