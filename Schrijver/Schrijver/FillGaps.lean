import Schrijver.ChargeStep

/-! # Accounting for the two changed vertex charges -/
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


omit [Fintype V] in
theorem lost_fill (hji : j ≠ i) :
    lost (fill G i j) S i = (lost G S i).erase j := by
  ext k
  rw [lost_mem,mem_erase,lost_mem,fill_adj hji]
  grind

omit [Fintype V] in
theorem gaps_fill (hji : j ≠ i) (hj : j ∈ lost G S i) :
    gaps (fill G i j) S i = gaps G S i - 1 := by
  rw [gaps,lost_fill hji,card_erase_of_mem hj]; rfl

omit [Fintype V] in
theorem gaps_unchanged (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    gaps (fill G i j) S k = gaps G S k := by
  have he : lost (fill G i j) S k = lost G S k := by
    ext w; simp only [lost_mem,fill_adj hji,hki,hkj,false_and,or_false]
  rw [gaps,gaps,he]

omit [Fintype V] in
theorem sum_two {M : Type} [AddCommMonoid M] (f : V → M)
    (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) :
    ∑ k ∈ S, f k = (∑ k ∈ (S.erase i).erase j, f k) + f j + f i := by
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨hji,hj⟩),sum_erase_add _ _ hi]

omit [Fintype V] in
theorem sum_after_fill {M : Type} [AddCommMonoid M] (f : ℕ → M)
    (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬ G.Adj i j) :
    (∑ k ∈ S, f (gaps (fill G i j) S k)) =
    (∑ k ∈ (S.erase i).erase j, f (gaps G S k)) + f (gaps G S j - 1) + f (gaps G S i - 1) := by
  have he : gaps (fill G i j) S j = gaps G S j - 1 := by
    rw [fill_comm]
    exact gaps_fill hji.symm (lost_mem.mpr ⟨hi,hji,fun h => ha h.symm⟩)
  rw [sum_two _ hi hj hji,he,gaps_fill hji (lost_mem.mpr ⟨hj,hji.symm,ha⟩)]
  congr 2
  refine sum_congr rfl fun k hk => ?_
  rw [gaps_unchanged hji (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]

omit [Fintype V] in
theorem total_fill (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬G.Adj i j) :
    (∑ k ∈ S, gaps (fill G i j) S k) < (∑ k ∈ S, gaps G S k) := by
  have hh := sum_after_fill (fun t => t) hi hj hji ha
  rw [hh,sum_two (gaps G S) hi hj hji]
  have he : 0 < gaps G S i := card_pos.mpr ⟨j,lost_mem.mpr ⟨hj,hji.symm,ha⟩⟩
  omega

omit [Fintype V] in
theorem bill_fill (hl : 0 < l) (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬G.Adj i j) :
    edgeRadius G S i j l / 2 + graphBill (fill G i j) S l ≤ graphBill G S l := by
  rw [graphBill,graphBill,sum_after_fill (fun t => bill S.card t l) hi hj hji ha,
    sum_two (fun k => bill S.card (gaps G S k) l) hi hj hji,edgeRadius]
  have h1 : j ∈ lost G S i := lost_mem.mpr ⟨hj,hji.symm,ha⟩
  have h2 : i ∈ lost G S j := lost_mem.mpr ⟨hi,hji,fun h => ha h.symm⟩
  linarith only [bill_gap hl hi h1,bill_gap hl hj h2]

end Schrijver.Circular
