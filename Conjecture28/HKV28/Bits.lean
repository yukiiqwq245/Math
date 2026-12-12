import HKV28.Edge
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! Uniform Boolean strings at a prescribed count. -/
abbrev Bits (d : ℕ) := Fin d → Bool

variable {d : ℕ}

def wt (s : Bits d) : ℕ := ∑ i, (s i).toNat
def flipBits (s : Bits d) : Bits d := fun i => !(s i)
def bcons (b : Bool) (s : Bits d) : Bits (d+1) := Fin.cons b s

@[simp] lemma bcons_zero (b : Bool) (s : Bits d) : bcons b s 0 = b := Fin.cons_zero _ _
@[simp] lemma bcons_succ (b : Bool) (s : Bits d) (i : Fin d) :
    bcons b s i.succ = s i := Fin.cons_succ _ _ _

lemma wt_flip (s : Bits d) : wt (flipBits s) + wt s = d := by
  rw [wt,wt,← sum_add_distrib]
  have he (i : Fin d) : (flipBits s i).toNat + (s i).toNat = 1 := by
    unfold flipBits; cases s i <;> rfl
  simp [he]

lemma wt_le (s : Bits d) : wt s ≤ d := by have := wt_flip s; omega

lemma wt_cons (b : Bool) (s : Bits d) : wt (bcons b s) = b.toNat + wt s := by
  simp only [wt,Fin.sum_univ_succ,bcons_zero,bcons_succ]

lemma bits_sum {M : Type} [AddCommMonoid M] (f : Bits (d+1) → M) :
    ∑ t, f t = (∑ s : Bits d, f (bcons true s)) + ∑ s : Bits d, f (bcons false s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
     Fintype.sum_bool]
  rfl

def mass (k : ℕ) (s : Bits d) : ℝ := if wt s = k then 1 / bin d k else 0

lemma mass_nonneg (k : ℕ) (s : Bits d) : 0 ≤ mass k s := by
  unfold mass
  split
  · exact div_nonneg zero_le_one (bin_nonneg _ _)
  · exact le_rfl

lemma mass_of_ne {s : Bits d} {k} (h : wt s ≠ k) : mass k s = 0 := if_neg h

lemma mass_cons0 (k : ℕ) (s : Bits d) :
    mass k (bcons false s) = ((d+1-k:ℕ):ℝ)/((d+1:ℕ):ℝ) * mass k s := by
  unfold mass
  simp only [wt_cons,Bool.toNat_false,zero_add]
  split
  · rename_i h
    have hk := h ▸ wt_le s
    have he : bin d k * ((d+1:ℕ):ℝ) = bin (d+1) k * ((d+1-k:ℕ):ℝ) := by
      unfold bin; exact_mod_cast Nat.choose_mul_succ_eq d k
    have hdp := bin_pos (show k ≤ d+1 by omega)
    field_simp [(bin_pos hk).ne',hdp.ne']
    nlinarith [he]
  · rw [mul_zero]

lemma mass_cons1 (k : ℕ) (s : Bits d) :
    mass k (bcons true s) = (k:ℝ)/((d+1:ℕ):ℝ) * mass (k-1) s := by
  cases k with
  | zero => simp [mass,wt_cons]
  | succ k =>
    unfold mass
    simp only [wt_cons,Bool.toNat_true,Nat.succ_sub_one,add_comm 1 (wt s),Nat.add_right_cancel_iff]
    split
    · rename_i h
      have hk : k ≤ d := h ▸ wt_le s
      have he : bin d k * ((d+1:ℕ):ℝ) = bin (d+1) (k+1) * ((k+1:ℕ):ℝ) := by
        unfold bin
        rw [← Nat.choose_symm hk,← Nat.choose_symm (Nat.succ_le_succ hk),Nat.succ_sub_succ_eq_sub]
        have ha := Nat.choose_mul_succ_eq d (d-k)
        rw [show d+1-(d-k)=k+1 by omega] at ha
        exact_mod_cast ha
      field_simp [(bin_pos hk).ne',(bin_pos (Nat.succ_le_succ hk)).ne']
      nlinarith [he]
    · rw [mul_zero]

lemma mass_sum {k : ℕ} (hk : k ≤ d) : ∑ s : Bits d, mass k s = 1 := by
  induction d generalizing k with
  | zero =>
    have h : k = 0 := by omega
    simp [mass,h,wt,bin]
  | succ d ih =>
    rw [bits_sum]
    simp_rw [mass_cons1,mass_cons0,← mul_sum]
    rw [ih (by omega : k-1 ≤ d)]
    by_cases h : k ≤ d
    · rw [ih h,Nat.cast_sub hk,mul_one,mul_one,← add_div,add_sub_cancel,
        div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
    · have he : k = d+1 := by omega
      rw [he,Nat.sub_self,Nat.cast_zero,zero_div,zero_mul,add_zero,
        div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),one_mul]

lemma wt_exists {k : ℕ} (hk : k ≤ d) : ∃ s : Bits d, wt s = k := by
  by_contra! he
  exact zero_ne_one ((sum_eq_zero fun s _ => mass_of_ne (he s)).symm.trans (mass_sum hk))

lemma mass_cond {M : Type} [AddCommMonoid M] [Module ℝ M]
    (k : ℕ) (g : ℕ → M) (hk : k ≤ d) :
    ∑ s : Bits d, mass k s • g (wt s) = g k := by
  calc
    _ = ∑ s : Bits d, mass k s • g k := by
      apply sum_congr rfl
      intro s _
      by_cases h : wt s = k
      · rw [h]
      · simp [mass_of_ne h]
    _ = _ := by rw [← sum_smul,mass_sum hk,one_smul]

def headMass (d k : ℕ) (b : Bool) : ℝ :=
  if b then k / (d:ℝ) else ((d-k:ℕ):ℝ) / d

theorem mass_cons (k : ℕ) (b : Bool) (s : Bits d) :
    mass k (bcons b s) = headMass (d+1) k b * mass (k-b.toNat) s := by
  cases b
  · exact mass_cons0 _ _
  · exact mass_cons1 _ _

lemma residual_le {k : ℕ} (hk : k ≤ d+1) (b : Bool)
    (h : headMass (d+1) k b ≠ 0) : k-b.toNat ≤ d := by
  cases b
  · by_contra! he
    simp only [Bool.toNat_false,Nat.sub_zero] at he
    exact h (by simp [headMass,show d+1-k=0 by omega])
  · simp only [Bool.toNat_true]; omega

end HKV
