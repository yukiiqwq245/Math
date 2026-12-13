import Schrijver.Angles

/-!
# A second-moment estimate for Section 11

The angle t in the paper is x - π/2 here. Thus the measure with density
proportional to cos(t)^b on [-π/2,π/2] becomes sin(x)^b on [0,π].
Only the definition and elementary integral facts in Schrijver.Angles are
needed. The estimate is independent of the main proof of Conjecture B.
-/

noncomputable section
namespace Schrijver.CosineMoment
open Real MeasureTheory
open Schrijver.Angle

def numerator (b : ℕ) : ℝ := mean fun x => sin x ^ b * (x-π/2)^2
def variance (b : ℕ) : ℝ := numerator b / H b
def D (t : ℝ) : ℝ := 7*t/(7*t^2+2)

/-- The two integrations by parts are combined in a single primitive. -/
theorem identity (n : ℕ) :
    ((n:ℝ)+2)*((n:ℝ)+1)*numerator n -
      ((n:ℝ)+2)^2*numerator (n+2) = 2*H (n+2) := by
  let f := fun x : ℝ =>
    ((n:ℝ)+2)*(sin x^(n+1)*cos x)*(x-π/2)^2 - 2*sin x^(n+2)*(x-π/2)
  let a := fun x : ℝ => ((n:ℝ)+2)*((n:ℝ)+1)*(sin x^n*(x-π/2)^2)
  let b := fun x : ℝ => ((n:ℝ)+2)^2*(sin x^(n+2)*(x-π/2)^2)
  let c := fun x : ℝ => 2*sin x^(n+2)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  have hd : ∀ x ∈ Set.uIcc 0 π, HasDerivAt f (a x-b x-c x) x := by
    intro x _
    have hz := (hasDerivAt_id' x).sub_const (π/2)
    have h1 := ((((hasDerivAt_sin x).pow (n+1)).mul (hasDerivAt_cos x)).const_mul
      ((n:ℝ)+2)).mul (hz.pow 2)
    have h2 := (((hasDerivAt_sin x).pow (n+2)).const_mul 2).mul hz
    unfold f a b c
    convert! h1.sub h2 using 1
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, Nat.reduceSub, show n+2-1 = n+1 by omega, pow_add, pow_one]
    linear_combination -((n:ℝ)+2)*((n:ℝ)+1)*sin x^n*(x-π/2)^2 * sin_sq_add_cos_sq x
  have he : mean (fun t => a t - b t - c t) = 0 := by
    rw [mean, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((ha.sub hb).sub hc).intervalIntegrable _ _)]
    simp [f]
  rw [mean_sub (f:=fun t => a t-b t) (ha.sub hb) hc,mean_sub ha hb] at he
  unfold a b c at he
  rw [mean_mul,mean_mul,mean_mul] at he
  exact sub_eq_zero.mp he

theorem variance_step (n : ℕ) :
    variance n = variance (n+2) + 2/((n:ℝ)+2)^2 := by
  have hn := H_pos n
  have hi := identity n
  rw [H_step] at hi
  rw [variance,variance,H_step]
  field_simp at hi ⊢
  linarith only [hi]

/-- A rough bound from the chord of sine suffices to control the tail. -/
theorem variance_rough (n : ℕ) : variance n ≤ 4/((n:ℝ)+2) := by
  have hn := H_pos n
  have h1 : numerator n ≤ 4*mixed n 1 := by
    unfold numerator mixed
    rw [← mean_mul]
    apply mean_mono (by fun_prop) (by fun_prop)
    intro x hx
    have hh : |x-π/2| ≤ π/2 := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
    have h2 := mul_abs_le_abs_sin hh
    rw [sin_sub_pi_div_two,abs_neg,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h2
    have h3 : |x-π/2| ≤ 2*|cos x| := by
      linarith only [h2,mul_le_mul_of_nonneg_left pi_lt_four.le (abs_nonneg (cos x))]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs,mul_pow,sq_abs] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg (sin_pos_of_mem_Ioo hx).le n)
    linarith only [h5]
  have h2 := mixed_step n 0
  rw [mixed_zero,H_step] at h2
  norm_num at h2
  rw [variance,div_le_iff₀ hn]
  apply h1.trans
  field_simp at h2 ⊢
  linarith only [h2]

theorem majorant_step {t : ℝ} (ht : 4 ≤ t) :
    D (t+1) + 2/t^2 < D (t-1) := by
  have hp : 0 < t := by linarith
  have ha : 0 < 7*(t-1)^2+2 := by positivity
  have hb : 0 < 7*(t+1)^2+2 := by positivity
  rw [← sub_pos,D,D]
  field_simp
  linarith only [show 0 < 7*t^2-81 by nlinarith]

/-- The excess over D strictly increases in steps of two. -/
theorem gap_step {n : ℕ} (hn : 2 ≤ n) :
    variance n - D ((n:ℝ)+1) < variance (n+2) - D (((n+2:ℕ):ℝ)+1) := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := majorant_step (by linarith : 4 ≤ (n:ℝ)+2)
  rw [show (n:ℝ)+2-1=n+1 by ring] at hh
  rw [variance_step n]
  push_cast
  linarith only [hh]

/-- A direct finite argument suffices, with no sum of an infinite series. -/
theorem variance_bound {b : ℕ} (hb : 2 ≤ b) :
    variance b < 7*((b:ℝ)+1)/(7*((b:ℝ)+1)^2+2) := by
  suffices h : ∀ n : ℕ, 2 ≤ n → variance n ≤ D ((n:ℝ)+1) by
    have h' := h (b+2) (by omega)
    change variance b < D ((b:ℝ)+1)
    linarith only [gap_step hb,h']
  intro n hn
  by_contra! hf
  let e := variance n - D ((n:ℝ)+1)
  have he : 0 < e := sub_pos.mpr hf
  have hie (k : ℕ) : e ≤ variance (n+2*k) - D (((n+2*k:ℕ):ℝ)+1) := by
    induction k with
    | zero => simp [e]
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.trans (gap_step (by omega)).le
  obtain ⟨k,hk⟩ := exists_nat_gt (4/e)
  have hm : (k:ℝ) ≤ ((n+2*k:ℕ):ℝ)+2 := by
    exact_mod_cast (by omega : k ≤ (n+2*k)+2)
  have hl : 4/(((n+2*k:ℕ):ℝ)+2) < e := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ he).mp (hk.trans_le hm)]
  have hp : 0 < D (((n+2*k:ℕ):ℝ)+1) := by unfold D; positivity
  linarith only [hl,hie k,hp,variance_rough (n+2*k)]

/-- In Section 11 the exponent is b=m+1 and mc=(m+2)/2. -/
theorem saving {m : ℕ} (hm : 15 ≤ m) :
    ((m:ℝ)+2)/2 * variance (m+1) < 1/2 - 1/(9*(m:ℝ)^2) := by
  have h : 15 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hq : 0 < 7*((m:ℝ)+2)^2+2 := by positivity
  have hh := variance_bound (by omega : 2 ≤ m+1)
  rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1:ℝ)+1=2 by norm_num] at hh
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left hh (by positivity)) ?_
  have he : 7*((m:ℝ)+2)^2+2 ≤ 9*(m:ℝ)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (m:ℝ)+1 by positivity)]
  have hn := one_div_le_one_div_of_le hq he
  refine le_trans ?_ (sub_le_sub_left hn (1/2))
  field_simp
  linarith

/-- The upper bound for the exceptional pair in (41) after cancelling m-1. -/
def pairError (m : ℕ) : ℝ :=
  ((m:ℝ)*((m:ℝ)+2)/2^(m+2))*√((2/π)/((m:ℝ)-1))

theorem power_bound {m : ℕ} (hm : 15 ≤ m) :
    9*(m:ℝ)^3*((m:ℝ)+2) < 2^(m+4) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm' : 15 ≤ (m:ℝ) := by exact_mod_cast hm
    have h := sub_nonneg.mpr hm'
    rw [show m+1+4 = m+4+1 by omega,pow_succ (2:ℝ) (m+4)]
    push_cast
    linarith only [ih,h,pow_nonneg h 2,pow_nonneg h 3,pow_nonneg h 4]

theorem pair_bound {m : ℕ} (hm : 15 ≤ m) : pairError m < 1/(9*(m:ℝ)^2) := by
  have hh : 15 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm' : 0 < (m:ℝ) := by linarith
  have hp : 0 < (m:ℝ)-1 := by linarith
  have hpi : 3 ≤ π := by
    have hs := Real.sin_le (show 0 ≤ π/6 by positivity)
    rw [Real.sin_pi_div_six] at hs
    linarith only [hs]
  have hz : √((2/π)/((m:ℝ)-1)) ≤ 1/4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    field_simp
    linarith only [mul_le_mul hpi (show 14 ≤ (m:ℝ)-1 by linarith) (by norm_num) pi_pos.le]
  have hi := power_bound hm
  rw [show m+4=m+2+2 by omega,pow_add _ (m+2)] at hi
  unfold pairError
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz (by positivity)) ?_
  field_simp
  linarith only [hi]

/-- The second moment and the exceptional-pair bound together cost less than 1/2. -/
theorem combined {m : ℕ} (hm : 15 ≤ m) :
    ((m:ℝ)+2)/2 * variance (m+1) + pairError m < 1/2 := by
  linarith only [saving hm, pair_bound hm]

end Schrijver.CosineMoment
end

#print axioms Schrijver.CosineMoment.identity
#print axioms Schrijver.CosineMoment.variance_bound
#print axioms Schrijver.CosineMoment.saving
#print axioms Schrijver.CosineMoment.pair_bound
#print axioms Schrijver.CosineMoment.combined
