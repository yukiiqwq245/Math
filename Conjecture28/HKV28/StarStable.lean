import HKV28.Closure
import HKV28.Profiles

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! Stability of the quota weights used by the permanent application. -/

variable {I : Type} [Fintype I] {r s : ℕ}

lemma loc_nonneg (r c k) : 0 ≤ loc r c k := mul_nonneg (bin_nonneg _ _) (factor_pos _ _ _).le
lemma loc_pos {c k} (h : k ≤ c) : 0 < loc r c k := mul_pos (bin_pos h) (factor_pos _ _ _)
lemma loc_zero {c k} (h : c < k) : loc r c k = 0 := by rw [loc,bin_eq_zero h,zero_mul]

lemma loc_large {c k} (h : r ≤ c) (hk : k ≤ r) : loc r c k = 1 / fact k := by
  rw [loc_eq (le_min (hk.trans h) hk),min_eq_right h, mul_div_cancel_right₀ _ (bin_pos hk).ne']

lemma loc_step {c} (hr : c < r) (k : ℕ) :
    loc r c k = loc r (c+1) k * ((c+1-k:ℕ):ℝ) / ((c+1:ℕ):ℝ) := by
  rw [loc,loc,factor,factor,max_eq_right hr.le,max_eq_right hr]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).mpr
  have he : bin c k * ((c+1:ℕ):ℝ) = bin (c+1) k * ((c+1-k:ℕ):ℝ) := by
    unfold bin; exact_mod_cast Nat.choose_mul_succ_eq c k
  rw [mul_right_comm (bin c k),he]
  ring

def raw (c : I → ℕ) (x : Comp I r) := ∏ i, loc r (c i) (x.val i)
def exps (r : ℕ) (i : I) (x : Comp I r) := x.val i
def wordHist (f : Fin r → I) : Comp I r := ⟨hist f, by rw [hist_sum, Fintype.card_fin]⟩

lemma wordHist_count (x : Comp I r) :
    (Fintype.card {f : Fin r → I // wordHist f = x} : ℂ) =
      (fact r : ℂ) * ∏ i, ((1/fact (x.val i) : ℝ) : ℂ) := by
  let e : {f : Fin r → I // wordHist f = x} ≃ {f : Fin r → I // hist f = x.val} :=
    Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
  have hh := word_count (Fin r) x.val (by rw [x.property,Fintype.card_fin])
  rw [Fintype.card_congr e]
  simp only [Fintype.card_fin] at hh
  simp only [Complex.ofReal_div,Complex.ofReal_one,prod_div_distrib,prod_const_one,
      ← mul_div_assoc,mul_one]
  refine (eq_div_iff (prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (fact_ne _))).mpr ?_
  unfold fact
  exact_mod_cast hh

lemma wordHist_prod (f : Fin r → I) (z : I → ℂ) :
    (∏ j, z (f j)) = ∏ i, z i ^ hist f i := by
  rw [← Fintype.prod_fiberwise f (fun j => z (f j))]
  apply prod_congr rfl
  intro i _
  calc
    _ = ∏ _ : {j // f j = i}, z i := by
      exact prod_congr rfl fun j _ => congrArg z j.property
    _ = _ := by simp [hist]

lemma initial_poly (c : I → ℕ) (h : ∀ i, r ≤ c i) (z : I → ℂ) :
    (∑ i, z i)^r = (fact r:ℂ) * polyVal (exps r) (fun x => (raw c x:ℂ)) z := by
  calc
    _ = ∏ _ : Fin r, ∑ i, z i := by simp
    _ = ∑ f : Fin r → I, ∏ j, z (f j) := by rw [Fintype.prod_sum]
    _ = _ := by
      rw [← Fintype.sum_fiberwise wordHist (fun f : Fin r → I => ∏ j, z (f j)),polyVal,mul_sum]
      apply sum_congr rfl
      intro x _
      let b := ∏ i, z i ^ exps r i x
      calc
        _ = ∑ _ : {f // wordHist f = x}, b := by
          apply sum_congr rfl
          intro f _
          rw [wordHist_prod]
          exact congrArg (fun y => ∏ i, z i ^ exps r i y) f.property
        _ = _ := by
          rw [sum_const,card_univ,nsmul_eq_mul,wordHist_count,raw,Complex.ofReal_prod]
          simp_rw [loc_large (h _) (comp_le x _)]
          rw [mul_assoc]

lemma raw_nonneg (c : I → ℕ) (x : Comp I r) : 0 ≤ raw c x :=
  prod_nonneg fun _ _ => loc_nonneg _ _ _

lemma raw_pos (c : I → ℕ) (x : Comp I r) (h : ∀ i, x.val i ≤ c i) : 0 < raw c x :=
  prod_pos fun i _ => loc_pos (h i)

lemma raw_bound (c : I → ℕ) (x : Comp I r) (h : raw c x ≠ 0) (i : I) : x.val i ≤ c i :=
  le_of_not_gt fun e => h (prod_eq_zero (mem_univ i) (loc_zero e))

def bump (c : I → ℕ) (i : I) := fun j => c j + if j = i then 1 else 0

lemma raw_step (c : I → ℕ) (i : I) (hi : c i < r) (x : Comp I r) :
    raw c x = raw (bump c i) x * ((c i+1-x.val i:ℕ):ℝ) / ((c i+1:ℕ):ℝ) := by
  unfold raw
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, loc r (bump c i j) (x.val j)) =
      ∏ j ∈ univ.erase i, loc r (c j) (x.val j) := by
    apply prod_congr rfl
    intro j hj
    simp [bump,(mem_erase.mp hj).1]
  rw [he,show bump c i i = c i+1 by simp [bump],loc_step hi]
  ring

theorem stable_raw (c : I → ℕ) (x : Comp I r) (h : ∀ i, x.val i ≤ c i) :
    Stable (exps r) (fun y => (raw c y:ℂ)) := by
  by_cases hc : ∀ i, r ≤ c i
  · intro z hz
    by_contra he
    have hv := initial_poly c hc z
    rw [he,mul_zero] at hv
    by_cases hr : r=0
    · simp [hr] at hv
    have : Nonempty I := by
      by_contra! hI
      exact hr (by simpa using x.property.symm)
    have hh : Up (∑ i, z i) := by
      unfold Up
      rw [Complex.im_sum]
      exact sum_pos (fun i _ => hz i) univ_nonempty
    exact pow_ne_zero r (up_ne hh) hv
  obtain ⟨i,hi⟩ := not_forall.mp hc
  have hl : c i < r := lt_of_not_ge hi
  have hm : ∀ j, x.val j ≤ bump c i j :=
    fun j => (h j).trans (Nat.le_add_right _ _)
  have hs := stable_raw (bump c i) x hm
  have ht := hs.cut i (d:=c i+1) (Nat.succ_pos _) (by
    intro y hy
    simpa [bump,exps] using raw_bound (bump c i) y hy i)
    (raw_nonneg (bump c i)) ⟨x,raw_pos _ _ hm,Nat.lt_succ_of_le (h i)⟩
  simp_rw [raw_step c i hl]
  exact ht
termination_by ∑ j, (r-c j)
decreasing_by
  apply sum_lt_sum
  · intro j _
    exact Nat.sub_le_sub_left (Nat.le_add_right _ _) _
  · exact ⟨i,mem_univ i,by simp only [bump,if_true]; omega⟩

def starVal (s : ℕ) {c : I → ℕ} (z : I → ℂ) (x : Star r c) :=
  ∏ i, (loc r (c i) (count x i) : ℂ) * z i ^ idx s (c i) (count x i)

lemma star_eval {c : I → ℕ} (h : ∑ i, c i = r+s) (z : I → ℂ) :
    polyVal (exps r) (fun y => (raw c y:ℂ)) z =
      (∑ x : Star r c, starVal s z x) * ∏ i, z i ^ (c i - s) := by
  unfold polyVal
  rw [sum_mul]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro x hx
    have h0 : raw c x = 0 := by
      by_contra! he
      exact hx ⟨⟨x,raw_bound _ _ he⟩,rfl⟩
    simp [h0]
  · intro x
    simp only [raw,Complex.ofReal_prod,starVal,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [mul_assoc,← pow_add,idx_add (star_bound h x i).1]
    rfl

theorem star_stable {c : I → ℕ} (h : ∑ i, c i = r+s) (z : I → ℂ) (hz : ∀ i, Up (z i)) :
    (∑ x : Star r c, starVal s z x) ≠ 0 := by
  obtain ⟨x⟩ := star_nonempty h
  have ht := stable_raw c x.val x.property z hz
  rw [star_eval h] at ht
  exact left_ne_zero_of_mul ht

theorem star_right {c : I → ℕ} (h : ∑ i, c i = r+s) (z : I → ℂ) (hz : ∀ i, Rt (z i)) :
    (∑ x : Star r c, starVal s z x) ≠ 0 := by
  obtain ⟨x⟩ := star_nonempty h
  have ht := stable_raw c x.val x.property (fun i => Complex.I*z i) (fun i => disk_up (hz i))
  have hm : polyVal (exps r) (fun y => (raw c y:ℂ)) (fun i => Complex.I*z i) =
      Complex.I^r * polyVal (exps r) (fun y => (raw c y:ℂ)) z := by
    rw [polyVal,polyVal,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,exps,y.property]
    ring
  rw [hm,star_eval h] at ht
  exact left_ne_zero_of_mul (right_ne_zero_of_mul ht)

end HKV
