import HKV28.Lifts
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Field

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! Factorial identities for an edge with capacity c, quotas r and s. -/

def bin (c k : ℕ) : ℝ := c.choose k
def normJ (r s : ℕ) := bin (r+s) r
def wd (r s c : ℕ) := min c r - (c-s)
def idx (s c k : ℕ) := k - (c-s)

def law (r s c k : ℕ) : ℝ := bin c k * bin (r+s-c) (r-k) / normJ r s

def factor (r c k : ℕ) := fact (max c r - k) / fact (max c r)
def loc (r c k : ℕ) := bin c k * factor r c k
def adjust (r s c : ℕ) := fact c * fact (r+s-c) /
    (fact (wd r s c) * normJ r s * fact (max c r) * fact (max c s))

variable {r s c k l i : ℕ}

lemma bin_pos (h : k ≤ c) : 0 < bin c k := by
  unfold bin
  exact_mod_cast Nat.choose_pos h

lemma bin_nonneg (c k : ℕ) : 0 ≤ bin c k := Nat.cast_nonneg _
lemma bin_eq_zero (h : c < k) : bin c k = 0 := by simp [bin,Nat.choose_eq_zero_of_lt h]

lemma bin_eq (h : k ≤ c) : bin c k = fact c / (fact k * fact (c-k)) := by
  apply (eq_div_iff (mul_ne_zero (fact_ne _) (fact_ne _))).mpr
  rw [← mul_assoc]
  unfold bin fact
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

lemma J_pos (r s) : 0 < normJ r s := bin_pos (Nat.le_add_right _ _)
lemma J_symm (r s) : normJ r s = normJ s r := by
  simp only [normJ,bin,add_comm s r,Nat.choose_symm_of_eq_add (n:=r+s) (a:=r) (b:=s) rfl]

lemma J_eq (r s) : normJ r s = fact (r+s) / (fact r * fact s) := by
  rw [normJ, bin_eq (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

lemma wd_symm (r s c) : wd r s c = wd s r c := by
  unfold wd
  omega

lemma feasible_idx (h : k + l = c) (hr : k ≤ r) (hs : l ≤ s) :
    idx s c k + idx r c l = wd r s c := by unfold idx wd; omega

lemma idx_le (hk : k ≤ min c r) : idx s c k ≤ wd r s c :=
  Nat.sub_le_sub_right hk _

lemma idx_add (hk : c - s ≤ k) : idx s c k + (c - s) = k := Nat.sub_add_cancel hk

lemma decode_le (hc : c ≤ r+s) (hi : i ≤ wd r s c) :
    c-s ≤ i + (c-s) ∧ i + (c-s) ≤ min c r := by unfold wd at hi; omega

lemma complement_iff (hk : c - s ≤ k) (hk' : k ≤ min c r)
    (hl : c - r ≤ l) (_hl' : l ≤ min c s) :
    idx s c k + idx r c l = wd r s c ↔ k + l = c := by
  unfold idx wd
  omega

lemma law_pos (hk : c-s ≤ k) (hk' : k ≤ min c r) : 0 < law r s c k :=
  div_pos (mul_pos (bin_pos (by omega)) (bin_pos (by omega))) (J_pos _ _)

lemma factor_pos (r c k) : 0 < factor r c k := div_pos (fact_pos _) (fact_pos _)

lemma adjust_pos (r s c) : 0 < adjust r s c :=
  div_pos (mul_pos (fact_pos _) (fact_pos _))
    (mul_pos (mul_pos (mul_pos (fact_pos _) (J_pos _ _)) (fact_pos _)) (fact_pos _))

lemma law_symm (h : k+l=c) (hr : k ≤ r) (hs : l ≤ s) :
    law r s c k = law s r c l := by
  rw [law, law, J_symm, add_comm r s]
  unfold bin
  rw [Nat.choose_symm_of_eq_add h.symm, Nat.choose_symm_of_eq_add
    (n:=s+r-c) (a:=r-k) (b:=s-l) (by omega)]

lemma loc_eq (hk : k ≤ min c r) :
    loc r c k = 1 / fact k * bin (min c r) k / bin r k := by
  have hh : k ≤ r := by omega
  rcases le_total c r with h|h
  · rw [loc, factor,min_eq_left h,max_eq_right h,bin_eq hh]
    field_simp [fact_ne]
  · rw [loc,factor,min_eq_right h,max_eq_left h,bin_eq (c:=c) (k:=k) (by omega), bin_eq hh]
    field_simp [fact_ne]

lemma fact_permutation (h : k+l=c) (hr : k ≤ r) (hs : l ≤ s) :
    fact k * fact l * fact (r-k) * fact (s-l) =
    fact (idx s c k) * fact (idx r c l) * fact (max c r-k) * fact (max c s-l) := by
  unfold idx
  rcases le_total c r with a|a <;> rcases le_total c s with b|b
  · rw [Nat.sub_eq_zero_of_le a,Nat.sub_eq_zero_of_le b,max_eq_right a,max_eq_right b]
    simp
  · rw [Nat.sub_eq_zero_of_le a,show k-(c-s) = s-l by omega, max_eq_right a,max_eq_left b,
      show c-l=k by omega,Nat.sub_zero]
    ring
  · rw [Nat.sub_eq_zero_of_le b,show l-(c-r) = r-k by omega,max_eq_left a,max_eq_right b,
      show c-k=l by omega,Nat.sub_zero]
    ring
  · rw [show k-(c-s) = s-l by omega,show l-(c-r) = r-k by omega,
      max_eq_left a,max_eq_left b,show c-k=l by omega,show c-l=k by omega]
    ring

lemma law_factorial (h : k+l=c) (hr : k ≤ r) (hs : l ≤ s) :
    law r s c k =
      fact c * fact (r+s-c) /
        (fact k * fact l * fact (r-k) * fact (s-l)) / normJ r s := by
  rw [law,bin_eq (show k ≤ c by omega),
    bin_eq (show r-k ≤ r+s-c by omega),show c-k=l by omega,show r+s-c-(r-k)=s-l by omega]
  ring

lemma edge_balance (h : k+l=c) (hr : k ≤ r) (hs : l ≤ s) :
    law r s c k * (factor r c k / adjust r s c) * factor s c l =
      bin (wd r s c) (idx s c k) := by
  have he := feasible_idx h hr hs
  rw [law_factorial h hr hs, fact_permutation h hr hs, factor, factor, adjust,
    bin_eq (show idx s c k ≤ wd r s c by omega), show wd r s c - idx s c k = idx r c l by omega]
  field_simp [fact_ne,(J_pos _ _).ne']

lemma edge_cf (h : k+l=c) (hr : k ≤ r) (hs : l ≤ s) :
    cf r k * cf s l / cf (r+s) c =
      bin c k * bin c l / law r s c k := by
  rw [cf,cf,cf,law_factorial h hr hs,J_eq,bin_eq (show k ≤ c by omega),
      bin_eq (show l ≤ c by omega),show c-k=l by omega,show c-l=k by omega]
  field_simp [fact_ne]

lemma edge_hard (h : k+l=c) (hr : k ≤ r) (hs : l ≤ s) :
    loc r c k / adjust r s c * loc s c l / bin (wd r s c) (idx s c k) =
      cf r k * cf s l / cf (r+s) c := by
  have hat := edge_balance h hr hs
  have hp := law_pos (s:=s) (c:=c) (k:=k) (r:=r) (by omega) (by omega)
  rw [edge_cf h hr hs, ← hat, loc, loc]
  field_simp [(factor_pos _ _ _).ne', (adjust_pos _ _ _).ne', hp.ne']

lemma coeff_pos {n} (m) (C : Sq n ℕ) : 0 < coeff m C :=
  mul_pos (pow_pos (fact_pos _) _)
    (prod_pos fun _ _ => prod_pos fun _ _ => cf_pos _ _)

lemma table_ratio {n} (C : Table n (r+s)) (x : Split r s C) :
    coeff r x.val.1.val * coeff s x.val.2.val / coeff (r+s) C.val =
    ((∏ i, ∏ j, cf r (x.val.1.val i j) * cf s (x.val.2.val i j) /
                  cf (r+s) (C.val i j))) / normJ r s ^ (2*n) := by
  simp only [coeff,prod_div_distrib,prod_mul_distrib,J_eq,div_pow,mul_pow]
  field_simp [fact_ne]

end HKV
