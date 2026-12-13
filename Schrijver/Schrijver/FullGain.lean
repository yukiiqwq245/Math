import Schrijver.Blend
import Schrijver.Tests

/-! # The full-vertex estimates for a single and a double deletion

All three endpoint estimates refer to the actual angular integrals.
The logical dependency for unbounded d is the list of scalar tests,
not an assumption about graph counts after deletion.
-/
noncomputable section
namespace Schrijver.Angle
open Real Scalar

theorem edge_G {d : ℕ} (hd : 2 ≤ d) :
    Open.G (z d) = log (2*((d:ℝ)-1)/d)/2 := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [← last_arg (by omega : 1 ≤ D),last_log (by omega : 1 ≤ D),Nat.cast_succ,add_sub_cancel_right]

theorem full_W {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    W d (z d) = -log (h d:ℝ) - log (M d) - log (2*((d:ℝ)-1)/d)/2 := by
  have hz := z_bounds hd
  have hx : 0 < 1-(z d:ℝ) := by linarith [hz.2]
  have hi : angular d d (z d) = (h d:ℝ) * (I d:ℝ) ∧ 0 < (h d:ℝ) := by
    obtain ⟨m,hm⟩ := he
    have hm' : d = 2*m := by omega
    rw [hm'] at hz ⊢
    rw [end_integral m hz.1,H_even]
    exact ⟨rfl,Binomial.c_pos m⟩
  have hp : 0 < (I d:ℝ) :=
    pos_of_mul_pos_right (hi.1 ▸ angular_pos le_rfl hz.1) hi.2.le
  rw [W,hi.1,log_mul hi.2.ne' hp.ne',M,log_mul (by positivity) hp.ne',
    log_sqrt hx.le,← edge_G hd,Open.G]
  ring

theorem full_W_bound {d : ℕ} (hd : 4 ≤ d) (he : Even d) (h : Tests d) :
    2*alpha d + d*(beta d - smallR d) < W d (z d) := by
  rw [full_W (by omega) he]
  linarith only [h.endpoint hd he]

theorem double {d t : ℕ} (hd : 4 ≤ d) (he : Even d) (h : Tests d)
    (ht : 2 ≤ t) (hu : t ≤ d) :
    2*alpha d + t*(beta d - smallR d) <
      -log (mom one (blend (1/((d:ℝ)-1))) t) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  have hs : 1/((d:ℝ)-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hz : (1-1/((d:ℝ)-1))/2 = (z d:ℝ) := by
    rw [z_formula]
    field_simp
    ring
  apply blend_interpolate (by positivity) hs _ _ ht hu
  · linarith only [(h.pairs hd).2.2]
  · rw [hz]
    exact full_W_bound hd he h

theorem single {d t : ℕ} (hd : 4 ≤ d) (he : Even d) (h : Tests d)
    (ht : 2 ≤ t) (hu : t ≤ d) {x δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ z d)
    (hs : Open.G x + ((d:ℝ)-1)*smallR d ≤ Open.G (z d) + ((d:ℝ)-1)*δ) :
    alpha d + t*(beta d - δ) < W t x := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  have hm : ∀ y : ℝ, 0 ≤ y →
      (y/((d:ℝ)-1))*Open.G x + y*smallR d ≤
        (y/((d:ℝ)-1))*Open.G (z d) + y*δ := by
    intro y hy
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hs hy]
  apply W_interpolate hx (a:=2) (b:=d) _ _ ht hu
  · have ht2 := (h.pairs hd).2.1
    rw [← Wtwo (z_bounds (by omega : 2 ≤ d)).1] at ht2
    push_cast
    linarith only [hm 2 (by norm_num),two_endpoint hd hx hx',ht2]
  · linarith only [hm d (by positivity), full_endpoint (by omega : 2 ≤ d) he hx hx',
      full_W_bound hd he h,(h.nonneg hd).1]

end Schrijver.Angle
