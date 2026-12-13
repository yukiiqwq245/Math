import Schrijver.PartialQ

/-! # A short expression for the four-step potential -/
noncomputable section
namespace Schrijver.Scalar
open Real Finset
open scoped Classical

open _root_.Schrijver.Bound Loop


def partProd (d n : ℕ) := ((List.range n).map fun j => 1 - g d j).prod

theorem part_cast (d n : ℕ) :
      (partProd d n:ℝ) =
        ∏ j ∈ range n, (1 - Open.arg ((d:ℝ)-1) j) := by
    unfold partProd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        Rat.cast_mul,Rat.cast_sub,Rat.cast_one,ih,arg_cast]

theorem part_sum {D j : ℕ} (hj : j ≤ D) :
    -log (partProd (D+1) (j+1):ℝ)/2 = Open.tot D j := by
  rw [part_cast,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    Real.log_prod (by
      intro k hk
      exact (sub_pos.mpr (arg_below ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hj))).ne'),
    sum_range_succ',Open.tot]
  simp only [Nat.cast_zero,Open.arg,Nat.cast_add,Nat.cast_one,zero_mul,zero_div,sub_zero,
    log_one,add_zero,Open.row,Open.G]
  rw [← Finset.sum_neg_distrib]
  simp_rw [div_eq_mul_inv]
  rw [sum_mul]

def fourCell (d : ℕ) : Bound :=
  PP d -ᵇ ((-1/2:ℚ)/((↑(d-4:ℕ):ℚ)+1)) •ᵇ logQ (partProd d (d-4+1))

theorem four_val {d : ℕ} (hd : 4 ≤ d) (he : Even d) :
    (fourCell d).val = recovered d 4 := by
  have hh : 2 ≤ d ∧ Even d := ⟨by omega,he⟩
  simp only [fourCell,minus,P_eq hh,times,logQ,recovered,left_open d (by omega) (by decide : 1 ≤ 4),
    Open.pot]
  push_cast
  have hu := part_sum (D:=d-1) (j:=d-4) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hu
  rw [← hu]
  ring

end Schrijver.Scalar
