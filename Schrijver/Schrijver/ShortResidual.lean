import Schrijver.ConfinedSets

/-! # A uniform short integral after removing three vertices -/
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


theorem bill_upper (hn : 18 ≤ N) (hl : 12 ≤ L) (he : 0 ≤ E)
    (hd : L ≤ N-E) (hm : 7*E ≤ 4*L) :
    bill N E L ≤ (9/16)*E/L := by
  have hp : 0 < L := by linarith
  have hq : 0 < N-E := by linarith
  have hr : 0 < N := by linarith
  have hc : surcharge (N-E) E L ≤ 9/8 := by
    have hx : E/(2*L) ≤ 2/7 := by field_simp; linarith
    unfold surcharge
    refine le_trans (b:=((3:ℝ)/4+2/7)*(1+1/12)) ?_ (by norm_num)
    gcongr; linarith
  have h1 : log N - log (N-E) ≤ E/(N-E) := by
    simpa only [sub_sub_cancel] using Est.tangent hr hq
  rw [bill,show 1/(N-E)-1/N = E/(N-E)/N by field_simp;ring]
  have h3 : E/(N-E) ≤ E/L := div_le_div_of_nonneg_left he hp hd
  have ht := mul_le_mul hc ((div_le_div_of_nonneg_right h3 hr.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn))
    (by positivity) (by norm_num)
  rw [mul_div_assoc]
  linarith only [ht,h1,h3]

omit [Fintype V] in
theorem Sparse.short_bill (h : Sparse G S W g) (hn : 18 ≤ S.card)
    (hl : g+12 ≤ S.card) (hg : 11*g ≤ 4*S.card) :
    graphBill G S ((S.card:ℝ)-g) ≤ 9/14 := by
  have hN : 18 ≤ (S.card:ℝ) := by exact_mod_cast hn
  have hM : (g:ℝ)+12 ≤ S.card := by exact_mod_cast hl
  have hL : 12 ≤ (S.card:ℝ)-g := by linarith
  have hP : 0 < (S.card:ℝ)-g := by linarith
  have hG : 11*(g:ℝ) ≤ 4*S.card := by exact_mod_cast hg
  have h1 (i) (hi : i ∈ S) : bill S.card (gaps G S i) ((S.card:ℝ)-g) ≤
      (9/16:ℝ)*gaps G S i/((S.card:ℝ)-g) := by
    have he : (gaps G S i:ℝ) ≤ g := by
      exact_mod_cast (by have := h.single i hi; omega : gaps G S i ≤ g)
    exact bill_upper hN hL (by positivity) (by linarith) (by linarith)
  have ht : (∑ i ∈ S, (gaps G S i:ℝ)) ≤ 2*g := by exact_mod_cast h.total
  refine (sum_le_sum h1).trans ?_
  rw [← sum_div,← mul_sum,div_le_iff₀ hP]
  linarith only [ht,hG]

theorem Sparse.one_short (h : Sparse G S W g) (hn : 18 ≤ S.card)
    (hl : g+12 ≤ S.card) (hg : 11*g ≤ 4*S.card)
    (ho : o ∈ S) (hw : o ∉ W) :
    J G S o ≤ scale S.card * (39/20) := by
  have hm : (g:ℝ) < S.card := by exact_mod_cast (by omega : g < S.card)
  have he := J_confined h.confined (sub_pos.mpr hm)
    (sub_le_sub_left (Nat.cast_le.mpr h.small) _) ho hw
  have ht : exp (graphBill G S ((S.card:ℝ)-g)) ≤ 39/20 := by
    have hh := _root_.Schrijver.Bound.lt_log
      (by decide +kernel : (9:ℚ)/14 < (Box.automatic (39/20)).lo)
    push_cast at hh
    exact (le_log_iff_exp_le (by norm_num)).mp ((h.short_bill hn hl hg).trans hh.le)
  rw [mul_comm (scale _)]
  exact he.trans (mul_le_mul ht (J_upper ho) (J_nonneg _ _ _) (by norm_num))

end Schrijver.Circular
