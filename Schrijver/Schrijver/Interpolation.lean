import Schrijver.Angles

/-! # Discrete log-convexity of angular moments

Cauchy–Schwarz at adjacent integer exponents suffices to interpolate
the two strict endpoint inequalities. The weight is allowed to vanish.
-/
noncomputable section
namespace Schrijver.Angle
open Real

def mom (w f : ℝ → ℝ) (n : ℕ) := mean fun t => w t * f t ^ n

structure MomentHyp (w f : ℝ → ℝ) : Prop where
  wc : Continuous w
  fc : Continuous f
  wn : ∀ t ∈ Set.Ioo 0 π, 0 ≤ w t
  fn : ∀ t ∈ Set.Ioo 0 π, 0 ≤ f t
  pos : ∀ n, 0 < mom w f n

theorem square {w f : ℝ → ℝ} (h : MomentHyp w f) (k : ℕ) :
    (mom w f (k+1))^2 ≤ mom w f k * mom w f (k+2) := by
  let X := mom w f k
  let Y := mom w f (k+1)
  have hw := h.wc
  have hf := h.fc
  have ha : mean (fun t => (2*X*Y)*(w t*f t^(k+1))) ≤
      mean (fun t => X^2*(w t*f t^(k+2)) + Y^2*(w t*f t^k)) := by
    apply mean_mono (by fun_prop) (by fun_prop)
    intro t ht
    have h0 := mul_nonneg (h.wn _ ht) (pow_nonneg (h.fn _ ht) k)
    simp only [pow_add,pow_one]
    linarith only [mul_nonneg h0 (sq_nonneg (X*f t - Y))]
  rw [mean_mul,mean_add (by fun_prop) (by fun_prop),mean_mul,mean_mul] at ha
  change 2*X*Y*Y ≤ X^2*mom w f (k+2) + Y^2*X at ha
  change Y^2 ≤ X*mom w f (k+2)
  apply le_of_mul_le_mul_left _ (h.pos k : 0 < X)
  linarith only [ha]

theorem logconvex {w f : ℝ → ℝ} (h : MomentHyp w f) (k : ℕ) :
    2*log (mom w f (k+1)) ≤ log (mom w f k)+log (mom w f (k+2)) := by
  have hv := log_le_log (pow_pos (h.pos _) _) (square h k)
  rw [log_pow,log_mul (h.pos k).ne' (h.pos _).ne'] at hv
  norm_num at hv
  exact hv

theorem between {u : ℕ → ℝ} (hc : ∀ j, 2*u (j+1) ≤ u j + u (j+2))
    {a b i : ℕ} (ha : u a < 0) (hb : u b < 0) (hl : a ≤ i) (hr : i ≤ b) : u i < 0 := by
  have up : ∀ j, a ≤ j → 0 ≤ u j → u j < u (j+1) := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun h => (ha.not_ge h).elim
    | succ j _ ih =>
      intro h
      have h0 : u j < u (j+1) := by
        rcases lt_or_ge (u j) 0 with h1|h1
        · exact h1.trans_le h
        · exact ih h1
      linarith only [hc j,h0]
  by_contra! hp
  have h : ∀ j, i ≤ j → 0 ≤ u j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact hp
    | succ j h ih => exact ih.trans (up j (hl.trans h) ih).le
  exact hb.not_ge (h b hr)

theorem interpolate {w f : ℝ → ℝ} (h : MomentHyp w f)
    {p q : ℝ} {a b i : ℕ}
    (ha : p+a*q < -log (mom w f a)) (hb : p+b*q < -log (mom w f b))
    (hl : a ≤ i) (hr : i ≤ b) :
    p+i*q < -log (mom w f i) := by
  let u (j : ℕ) := p+j*q+log (mom w f j)
  have hc : ∀ j, 2*u (j+1) ≤ u j + u (j+2) := by
    intro j
    unfold u
    push_cast
    linarith only [logconvex h j]
  have h1 : u a < 0 := by unfold u; linarith
  have h2 : u b < 0 := by unfold u; linarith
  have he := between hc h1 h2 hl hr
  unfold u at he
  linarith

end Schrijver.Angle
