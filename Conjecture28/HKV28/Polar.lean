import HKV28.Network
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial
open scoped ComplexConjugate

/-! One-step polarization, using the image of a half-plane under inversion. -/

def Up (z : ℂ) : Prop := 0 < z.im
def Rt (z : ℂ) : Prop := 0 < z.re

lemma up_ne {x : ℂ} (h : Up x) : x ≠ 0 := by
  intro e
  simp [e,Up] at h

lemma reflected (x z : ℂ) :
    ‖conj x - z‖ ^ 2 - ‖x - z‖ ^ 2 = 4 * x.im * z.im := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  ring

lemma reflection_le {x z : ℂ} (hx : Up x) (hz : ¬ Up z) :
    ‖1 + (conj x - x) * (1 / (x-z))‖ ≤ 1 := by
  unfold Up at *
  have hne : x-z ≠ 0 := sub_ne_zero.mpr fun e => hz (e ▸ hx)
  rw [show 1 + (conj x - x) * (1 / (x-z)) = (conj x - z)/(x-z) by field_simp; ring,
    norm_div,div_le_one (norm_pos_iff.mpr hne)]
  have h := reflected x z
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*x.im by positivity) (le_of_not_gt hz)
  nlinarith [norm_nonneg (x-z),norm_nonneg (conj x-z)]

lemma reflection_gt {x y : ℂ} (hx : Up x) (hy : Up y) (hne : x-y ≠ 0) :
    1 < ‖1 + (conj x - x) * (1 / (x-y))‖ := by
  unfold Up at *
  rw [show 1 + (conj x - x) * (1 / (x-y)) = (conj x - y)/(x-y) by field_simp; ring,
    norm_div,one_lt_div (norm_pos_iff.mpr hne)]
  have h := reflected x y
  have : 0 < 4*x.im*y.im := by positivity
  nlinarith [norm_nonneg (x-y),norm_nonneg (conj x-y)]

lemma multiset_bound (S : Multiset ℂ) (x : ℂ) (hx : Up x) (h : ∀ z ∈ S, ¬ Up z)
    (d : ℕ) (hd : S.card ≤ d) :
    ‖(d:ℂ) + (conj x - x) * (S.map fun z => 1 / (x-z)).sum‖ ≤ (d:ℝ) := by
  induction S using Multiset.induction_on generalizing d with
  | empty => simp
  | @cons z S ih =>
    cases d with
    | zero => simp at hd
    | succ d =>
      have hb := ih (fun z' hz' => h z' (Multiset.mem_cons_of_mem hz')) d (by simpa using hd)
      have ha := reflection_le hx (h z (Multiset.mem_cons_self _ _))
      rw [Multiset.map_cons,Multiset.sum_cons,Nat.cast_succ,Nat.cast_succ]
      set T := (S.map fun z => 1 / (x-z)).sum
      rw [show (d:ℂ)+1+(conj x-x)*(1/(x-z)+T) =
        ((d:ℂ)+(conj x-x)*T)+(1+(conj x-x)*(1/(x-z))) by ring]
      exact (norm_add_le _ _).trans (add_le_add hb ha)

lemma polar_step {p : ℂ[X]} {d : ℕ} (hd : 0 < d) (hp : p.natDegree ≤ d)
    (h : ∀ z, Up z → p.eval z ≠ 0) {x y : ℂ} (hx : Up x) (hy : Up y) :
    p.eval x + ((y-x)/d) * p.derivative.eval x ≠ 0 := by
  have hp0 : p ≠ 0 := by intro he; simpa [he] using h x hx
  have hr : ∀ z ∈ p.roots, ¬ Up z :=
    fun z hz huv => h z huv ((mem_roots hp0).mp hz)
  have hs := IsAlgClosed.splits p
  rw [hs.eval_derivative_eq_eval_mul_sum (h x hx)]
  set L := (p.roots.map fun z => 1 / (x-z)).sum
  have hb := multiset_bound p.roots x hx hr d (by rwa [← hs.natDegree_eq_card_roots])
  change ‖(d:ℂ)+(conj x-x)*L‖ ≤ (d:ℝ) at hb
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  intro bad
  have he : (d:ℂ) = (x-y)*L := by
    have hh := h x hx
    field_simp at bad
    apply mul_left_cancel₀ hh
    linear_combination bad
  have hne : x-y ≠ 0 := fun h0 => hd' (by rw [he,h0,zero_mul])
  have he' : (d:ℂ)+(conj x-x)*L = (d:ℂ)*(1+(conj x-x)*(1/(x-y))) := by
    rw [he]
    field_simp
  rw [he',norm_mul,Complex.norm_natCast] at hb
  exact (not_lt_of_ge hb) (lt_mul_of_one_lt_right (Nat.cast_pos.mpr hd) (reflection_gt hx hy hne))

/-- Polarize off one of the d slots of a variable of degree at most d. -/
def mix (d k : ℕ) (x y : ℂ) :=
  ((d-k:ℕ):ℂ)/d * x^k + (k:ℂ)/d * y * x^(k-1)

lemma mix_eq {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) (x y : ℂ) :
    mix d k x y = x^k + (y-x)/d * ((k:ℂ) * x^(k-1)) := by
  unfold mix
  rw [Nat.cast_sub hk]
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  cases k with
  | zero => simp [hd']
  | succ k =>
    rw [pow_succ,Nat.succ_sub_one]
    field_simp
    ring

variable {A : Type} [Fintype A]
def univar (w : A → ℂ) (k : A → ℕ) : ℂ[X] :=
  ∑ a, C (w a) * X ^ k a

lemma eval_univar (w : A → ℂ) (k : A → ℕ) (x : ℂ) :
    (univar w k).eval x = ∑ a, w a * x ^ k a := by
  simp only [univar,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

lemma d_univar (w : A → ℂ) (k : A → ℕ) (x : ℂ) :
    (univar w k).derivative.eval x =
      ∑ a, w a * ((k a:ℂ) * x^(k a-1)) := by
  simp only [univar,derivative_sum,derivative_C_mul,derivative_X_pow,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

lemma deg_univar {d : ℕ} (w : A → ℂ) (k : A → ℕ) (hk : ∀ a, k a ≤ d) :
    (univar w k).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le (hk a))

lemma polar_mix {d : ℕ} (hd : 0 < d) (w : A → ℂ) (k : A → ℕ) (hk : ∀ a, k a ≤ d)
    (h : ∀ z, Up z → (∑ a, w a * z^(k a)) ≠ 0)
    {x y : ℂ} (hx : Up x) (hy : Up y) :
    (∑ a, w a * mix d (k a) x y) ≠ 0 := by
  have hh := polar_step hd (deg_univar w k hk)
    (fun z hz => by rw [eval_univar]; exact h z hz) hx hy
  rw [eval_univar,d_univar,mul_sum,← sum_add_distrib] at hh
  refine ne_of_eq_of_ne (sum_congr rfl ?_) hh
  intro a _
  rw [mix_eq hd (hk a)]
  ring

lemma disk_up {z : ℂ} (hz : 0 < z.re) : Up (Complex.I*z) := by
  simpa [Up] using hz

end HKV
