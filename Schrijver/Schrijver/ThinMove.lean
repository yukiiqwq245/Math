import Schrijver.TablePrice
import Schrijver.BlockBudget

/-! # Strict descent for three or four common neighbours -/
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

theorem price_move (he : EvenDegrees G) (hp : Above G price)
    (hm : 4 ≤ d) (hc : ∀ i ∈ W, deg G i = c) (hu : c ≤ B.card+1)
    (hf : price d < price c) : Descends G price S := by
  have ha := h.core_budget he hp
  have hb := h.thin_cost he hm hc hu
  have hk : 0 < W.card := lt_of_lt_of_le (by decide : 0<3) h.size_bound
  have hs : (W.card:ℝ) + B.card = d+1 := by exact_mod_cast h.total
  have hh : W.card * price d < W.card * price c :=
    mul_lt_mul_of_pos_left hf (by exact_mod_cast hk)
  rw [sum_congr rfl (fun _ hi => congrArg price (hc _ hi)),sum_const,nsmul_eq_mul] at ha
  rw [← hs] at hb
  have h1 : slack G price (S \ (B ∪ W)) < slack G price S := by
    rw [slack,slack]
    linarith only [ha,hb,hh]
  have h2 : (S \ (B ∪ W)).card < S.card := by
    rw [card_sdiff_of_subset h.within,h.order]
    have hx := card_le_card h.within
    rw [h.order] at hx
    omega
  exact ⟨_,h2,h1.le,fun _ => h1⟩

theorem thin_move (he : EvenDegrees G) (hp : Above G price)
    (hm : 4 ≤ d) (hk : W.card ≤ 4) (hf : price d < price (d-2)) :
    Descends G price S := by
  have hs := h.total
  have he' := h.toBlock.even he
  apply h.price_move he hp hm _ (by omega : d-2 ≤ B.card+1) hf
  intro i hi
  obtain ⟨_,ha,hb⟩ := h.capacities he hi
  obtain ⟨k,hk⟩ := he i
  obtain ⟨m,hm⟩ := he'
  omega

end TwinSet

end Schrijver.Loop
