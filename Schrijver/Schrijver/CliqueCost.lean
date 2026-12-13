import Schrijver.Remaining
import Schrijver.ScaleThree

/-! # The recursion for absolute complete-graph integrals -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def recurFactor (b : ℕ) := (((b:ℝ)+2)*(b+1)/2) * basicRate b

theorem clique_cost {A : ℝ} (hi : i ∈ S) (hm : S.card = m+3)
    (hp : 0 < m) (h : ∀ U : Finset V, U.card = m → I ⊤ U ≤ A) :
    costOutside ⊤ S i ≤ A * recurFactor m := by
  have hh (p : V × V) (hw : p ∈ web (S.erase i)) :
      part ⊤ S i p.1 p.2 ≤ A * basicRate m := by
    let U := remain S i p.1 p.2
    have hn : U.card = m := Nat.add_right_cancel ((remain_card hi hw).trans hm)
    have hu := web_triple hw
    have ht := remaining_bound (G:=⊤) hi hw (Subset.refl U) (hn.symm ▸ hp)
      (fun l hl => common_top hu hl)
    rw [rate_top _ hu,show (remain S i p.1 p.2).card = m from hn] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (h _ hn) (basic_nn m))
  refine (sum_le_sum hh).trans_eq ?_
  have he : (S.erase i).card = m+2 := by rw [card_erase_of_mem hi,hm]; omega
  rw [sum_const,nsmul_eq_mul,web_count,he,Nat.cast_add,Nat.cast_ofNat,recurFactor]
  ring

def tailRate (b : ℕ) (q : ℝ) := (1/2:ℝ)^b * (3*((b:ℝ)+2)/q)

theorem rate_bound {q : ℝ} (hm : 3 ≤ m) (hp : 0 < q) (hq : q^2 ≤ (m:ℝ)) :
    scale m * recurFactor m ≤ scale (m+3) * tailRate m q := by
  have h : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have hh : 0 < (m:ℝ) := by linarith
  have hn := H_square (by omega : 1 ≤ m)
  have ht := hn.trans (div_le_div_of_nonneg_right density hh.le)
  have hb := ratio_nine h hp hq
  have hs := scale_pos ((m:ℝ)+3)
  unfold recurFactor basicRate tailRate
  calc
    _ ≤ (9*(m:ℝ)^2/q * scale (m+3)) * (((m+2)*(m+1)/2) *
        ((1/2:ℝ)^m * ((16/25)/(m:ℝ)) * ((3/2)*(16/25)*(1/((m:ℝ)*(m+1)))))) := by
      gcongr ?_ * (_ * (_ * ?_ * (_ * ?_ * _)))
      exact density
    _ ≤ _ := by
      field_simp
      linarith

end Schrijver.Circular
