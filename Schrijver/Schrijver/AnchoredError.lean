import Schrijver.CommonCount
import Schrijver.UnitCost

/-! # Discount for pairs of universal vertices in the triangle sum -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Marginal
variable {k o : V} {a b t r : ℝ}


variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}

variable {N D E L : ℝ} {e : ℕ}

variable {g : ℕ}

variable {b : ℕ} {p : V × V} {A q : ℝ}


def saving (T : Finset V) (p : V × V) : ℝ := if p ∈ web T then 45/32 else 0

theorem Sparse.one_triangle (h : Sparse G S W g) (ho : o ∈ S) (hw : o ∉ W)
    (hg : 6 ≤ g) (hb : S.card = b+g+1) (hp : p ∈ web (S.erase o))
    (ht : T ⊆ S.erase o \ W) (hb' : 0 < b) (ha : 0 ≤ A)
    (hi : I G (remain S o p.1 p.2) ≤ A) :
    part G S o p.1 p.2 ≤ A * unitCost b * (factorPair G b p.1 p.2 - saving T p) := by
  obtain ⟨hj,hk,hn⟩ := mem_web hp
  have hj' := (mem_erase.mp hj).2
  have hk' := (mem_erase.mp hk).2
  have h1 := h.confined.univ_adj ho hj' (mem_erase.mp hj).1.symm hw
  have h2 := h.confined.univ_adj ho hk' (mem_erase.mp hk).1.symm hw
  rw [saving]
  split
  · rename_i hp'
    obtain ⟨h3,h4,_⟩ := mem_web hp'
    have hu := (mem_sdiff.mp (ht h3)).2
    have hv := (mem_sdiff.mp (ht h4)).2
    let R := remain S o p.1 p.2
    have hs : b+4 ≤ R.card := by
      have he := remain_card ho hp
      unfold R; omega
    have hr : 0 < R.card := by omega
    have hf (z) (hz : z ∈ R) : Common G o p.1 p.2 z := by
      obtain ⟨hz,h5,h6,h7⟩ := mem_remain.mp hz
      exact ⟨h.confined.univ_adj ho hz h5.symm hw,h.confined.univ_adj hj' hz h6.symm hu,
        h.confined.univ_adj hk' hz h7.symm hv⟩
    have hh := remaining_bound ho hp (Subset.refl R) hr hf
    have hadj := h.confined.univ_adj hj' hk' hn hu
    rw [rate_formula h1 h2 hn hr,factorPair,miss_eq hn,if_pos hadj,mul_zero,add_zero] at hh
    rw [factorPair,miss_eq hn,if_pos hadj,mul_zero,add_zero]
    refine hh.trans ((mul_le_mul hi (mul_le_mul_of_nonneg_right
      ((exact_le_unit hr).trans (unit_decay hb' hs)) (by norm_num : (0:ℝ) ≤ 3/2))
      (by unfold unitExact; positivity) ha).trans_eq ?_)
    ring
  · obtain ⟨U,hu,he,hc⟩ := h.common_card ho hw hb hp
    have hh := remaining_bound ho hp hu (by omega) hc
    rw [he,rate_formula h1 h2 hn hb'] at hh
    rw [sub_zero,mul_assoc]
    exact hh.trans (mul_le_mul hi (mul_le_mul_of_nonneg_right
      (exact_le_unit hb') (pair_positive _ _ _ _))
      (mul_nonneg (by unfold unitExact; positivity) (pair_positive _ _ _ _)) ha)

def weightSum (b g : ℝ) := 3/64*b*(b-1) + 2*b*g + (3/4*g+1/4)*g

theorem weight_nn (hb : 1 ≤ N) (hg : 0 ≤ E) : 0 ≤ weightSum N E := by
  have : 0 ≤ N-1 := sub_nonneg.mpr hb
  have : 0 ≤ N := by linarith
  unfold weightSum; positivity

theorem sum_save (ht : T ⊆ S) :
    ∑ p ∈ web S, saving T p = 45/32*((T.card:ℝ)*(T.card-1)/2) := by
  simp only [saving,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (web_mono ht),
    sum_const,nsmul_eq_mul,web_count]
  ring

theorem Sparse.sum_costs (h : Sparse G S W g) (ho : o ∈ S)
    (hb : S.card = b+g+1) (ht : T ⊆ S.erase o \ W) (he : T.card = b) :
    (∑ p ∈ web (S.erase o), (factorPair G b p.1 p.2 - saving T p)) ≤ weightSum b g := by
  have hs : (S.erase o).card = b+g := by rw [card_erase_of_mem ho,hb]; omega
  simp only [factorPair,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_save (ht.trans sdiff_subset),he,sum_const,nsmul_eq_mul,web_count,hs,Nat.cast_add,
    weightSum]
  linarith only [mul_le_mul_of_nonneg_left (h.missing_pairs o)
    (show 0 ≤ (b:ℝ)/2+1 by positivity)]

theorem Sparse.outer_sum (h : Sparse G S W g) (ho : o ∈ S) (hw : o ∉ W)
    (hg : 6 ≤ g) (hb : S.card = b+g+1) (hb' : 0 < b) (ha : 0 ≤ A)
    (hi : ∀ U ⊆ S, U.card+3 = S.card → I G U ≤ A) :
    costOutside G S o ≤ A * unitCost b * weightSum b g := by
  obtain ⟨T,ht,he⟩ := h.outer_set ho hb
  have hh (p : V × V) (hp : p ∈ web (S.erase o)) :=
    h.one_triangle ho hw hg hb hp ht hb' ha
      (hi _ (fun _ hz => (mem_remain.mp hz).1) (remain_card ho hp))
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum_costs ho hb ht he) (by unfold unitCost; positivity)

end Schrijver.Circular
