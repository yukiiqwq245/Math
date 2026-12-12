import HKV28.Rayleigh

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! The count transition kernel has the same sign of minors as the cut model. -/

variable {d : ℕ} {t : ℝ}

lemma soft_bi (h0 : 0 ≤ t) (h1 : t < 1) :
    Bi firstBit lastBit (fun b => ((soft t b.1 b.2:ℝ):ℂ)) := by
  apply (two_bi (fun b => soft t b.1 b.2) (soft_pos h0 h1 _ _)).mpr
  simp [soft]
  nlinarith

def bitsEquiv (d : ℕ) : (Fin d → Bool × Bool) ≃ Bits d × Bits d where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun x := fun i => (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def softProd (d : ℕ) (t : ℝ) (b : Bits d × Bits d) := ∏ i, soft t (b.1 i) (b.2 i)

lemma softprod_bi (h0 : 0 ≤ t) (h1 : t < 1) (d : ℕ) :
    Bi (fun b => wt b.1) (fun b => wt b.2) (fun b => (softProd d t b:ℂ)) := by
  intro x y hx hy
  have h := soft_bi h0 h1 x y hx hy
  have hh : (∏ _ : Fin d, ∑ a : Bool × Bool, ((soft t a.1 a.2:ℝ):ℂ) * x ^ firstBit a * y ^ lastBit a) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ => h)
  rw [Fintype.prod_sum] at hh
  refine ne_of_eq_of_ne (Fintype.sum_equiv (bitsEquiv d).symm _ _ ?_) hh
  intro a
  simp only [softProd,Complex.ofReal_prod,prod_mul_distrib,prod_pow_eq_pow_sum,firstBit,lastBit,
    bitsEquiv,Equiv.coe_fn_symm_mk,wt]

lemma kernel_entry (d : ℕ) (t : ℝ) (k l : ℕ) :
    kernel d t k l =
      entry (fun b => wt b.1) (fun b => wt b.2) (softProd d t) k l / (bin d k * bin d l) := by
  rw [kernel_real,entry,Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro a _
  rw [sum_div]
  apply sum_congr rfl
  intro b _
  by_cases h : wt a = k <;> by_cases g : wt b = l <;>
    simp [mass,softProd,h,g]
  ring

lemma scale_anti {d : ℕ} {M : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (h : AntiTP d M) (hp : ∀ i, i ≤ d → 0 < b i) : AntiTP d (fun i j => M i j / (b i * b j)) := by
  intro i u j v hi hu hj hv
  dsimp
  rw [div_mul_div_comm,div_mul_div_comm,show b i * b v * (b u * b j) = b i * b j * (b u * b v) by ring]
  apply div_le_div_of_nonneg_right (h i u j v hi hu hj hv)
  exact (mul_pos (mul_pos (hp i (hi.trans hu)) (hp j (hj.trans hv))) (mul_pos (hp u hu) (hp v hv))).le

lemma kernel_anti (h0 : 0 ≤ t) (h1 : t < 1) (d : ℕ) : AntiTP d (kernel d t) := by
  have hm (i : ℕ) (hi : i ≤ d) (j : ℕ) (hj : j ≤ d) :
      0 < entry (fun b => wt b.1) (fun b => wt b.2) (softProd d t) i j := by
    apply entry_pos _ _ _ (fun _ => prod_pos fun _ _ => soft_pos h0 h1 _ _)
    obtain ⟨x,hx⟩ := wt_exists hi
    obtain ⟨y,hy⟩ := wt_exists hj
    exact ⟨(x,y),hx,hy⟩
  have ha := bi_anti (d:=d) (k:=fun b : Bits d × Bits d => wt b.1)
    (l:=fun b => wt b.2) (w:=softProd d t) (fun b => wt_le b.1) (fun b => wt_le b.2)
    (softprod_bi h0 h1 d) hm
  rw [show kernel d t = (fun i j => entry (fun b => wt b.1) (fun b => wt b.2)
          (softProd d t) i j / (bin d i * bin d j)) from funext fun i => funext fun j => kernel_entry _ _ _ _]
  exact scale_anti ha fun _ hi => bin_pos hi

end HKV
