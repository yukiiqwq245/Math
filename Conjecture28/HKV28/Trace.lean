import HKV28.KernelTP

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-!
Trace-square comparison. For uncomplemented counts both matrices have
nonpositive ordered minors. Their corresponding products are nonnegative.
-/

def minor (M : ℕ → ℕ → ℝ) (i k j l : ℕ) := M i j * M k l - M i l * M k j

lemma minor_flip (M : ℕ → ℕ → ℝ) (i k j l) : minor M k i j l = -minor M i k j l := by
  unfold minor; ring

lemma minor_flip' (M : ℕ → ℕ → ℝ) (i k j l) : minor M i k l j = -minor M i k j l := by
  unfold minor; ring

lemma anti_minor {d : ℕ} {M K : ℕ → ℕ → ℝ} (hM : AntiTP d M) (hK : AntiTP d K)
    (i k j l : ℕ) (hi : i ≤ d) (hk : k ≤ d) (hj : j ≤ d) (hl : l ≤ d) :
    0 ≤ minor M i k j l * minor K i k j l := by
  have ho (a b c e) (hab : a ≤ b) (hb : b ≤ d) (hc : c ≤ e) (he : e ≤ d) :
      0 ≤ minor M a b c e * minor K a b c e :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hM a b c e hab hb hc he))
      (sub_nonpos.mpr (hK a b c e hab hb hc he))
  have hr (a b) (hab : a ≤ b) (hb : b ≤ d) :
      0 ≤ minor M a b j l * minor K a b j l := by
    rcases le_total j l with h | h
    · exact ho a b j l hab hb h hl
    · rw [minor_flip',minor_flip' K,neg_mul_neg]
      exact ho a b l j hab hb h hj
  rcases le_total i k with h | h
  · exact hr i k h hk
  · rw [minor_flip,minor_flip K,neg_mul_neg]
    exact hr k i h hi

variable {A : Type} [Fintype A] {d : ℕ}

lemma collect (d : ℕ) (x y : A → ℕ) (w : A → ℝ) (hx : ∀ a, x a ≤ d)
    (hy : ∀ a, y a ≤ d) (f : ℕ → ℕ → ℝ) :
    (∑ a, w a * f (x a) (y a)) =
     ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), entry x y w i j * f i j := by
  simp only [entry,sum_mul]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have h1 := mem_range.mpr (Nat.lt_succ_of_le (hx a))
  have h2 := mem_range.mpr (Nat.lt_succ_of_le (hy a))
  simp only [ite_and,ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq,h1,h2,if_true]

lemma sign_sum (d : ℕ) (M K : ℕ → ℕ → ℝ) (hM : AntiTP d M) (hK : AntiTP d K)
    (i k : ℕ) (hi : i ≤ d) (hk : k ≤ d) :
    0 ≤ ∑ j ∈ range (d+1), ∑ l ∈ range (d+1), M i j * M k l * minor K i k j l := by
  let h := fun j l => M i j * M k l * minor K i k j l
  let J := range (d+1)
  have hp : 0 ≤ ∑ j ∈ J, ∑ l ∈ J, (h j l + h l j) := by
    apply sum_nonneg
    intro j hj
    apply sum_nonneg
    intro l hl
    have he := anti_minor hM hK i k j l hi hk
      (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hl))
    unfold h
    rw [minor_flip' K i k j l]
    exact he.trans_eq (by unfold minor; ring)
  simp only [sum_add_distrib] at hp
  rw [sum_comm (f:=fun j l => h l j)] at hp
  change 0 ≤ ∑ j ∈ J, ∑ l ∈ J, h j l
  linarith only [hp]

theorem trace_switch (d : ℕ) (x y : A → ℕ) (w : A → ℝ) (K : ℕ → ℕ → ℝ)
    (hx : ∀ a, x a ≤ d) (hy : ∀ a, y a ≤ d)
    (hM : AntiTP d (entry x y w)) (hK : AntiTP d K) :
    (∑ a, ∑ b, w a * w b * (K (x a) (y b) * K (x b) (y a))) ≤
      (∑ a, w a * K (x a) (y a))^2 := by
  let M := entry x y w
  let J := range (d+1)
  let F := fun i j => ∑ k ∈ J, ∑ l ∈ J, M k l * minor K i k j l
  have hF (a : A) :
      (∑ b, w b * minor K (x a) (x b) (y a) (y b)) = F (x a) (y a) :=
    collect d x y w hx hy (fun k l => minor K (x a) k (y a) l)
  have ht : 0 ≤ ∑ a, w a * F (x a) (y a) := by
    rw [collect d x y w hx hy F]
    apply sum_nonneg
    intro i hi
    simp only [F,mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_nonneg
    intro k hk
    exact sign_sum d M K hM hK i k (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hk))
  simp_rw [← hF,mul_sum] at ht
  rw [pow_two,sum_mul]
  simp only [mul_sum]
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  refine ht.trans_eq (sum_congr rfl ?_)
  intro a _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  unfold minor
  ring

end HKV
