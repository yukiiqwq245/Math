import Schrijver.WallisBound
import Schrijver.Bounds

/-! # Elementary real-variable estimates used in the uniform bounds -/
noncomputable section
namespace Schrijver.Est
open Real Wallis

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y)/y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rwa [log_div hx.ne' hy.ne', div_sub_one hy.ne'] at h

theorem support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)/x ≤ log x - log y := by
  have h := tangent hy hx
  rw [show y-x = -(x-y) by ring,neg_div] at h
  linarith

theorem quadratic {x : ℝ} (hx : 0 ≤ x) : x-x^2/2 ≤ log (1+x) := by
  refine le_trans ?_ (LogBounds.lower (by linarith : 1 ≤ 1+x))
  field_simp
  nlinarith [pow_nonneg hx 3]

theorem cubic {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) ≤ x-x^2/2+x^3/3 := by
  have hh := LogBounds.from_derivative (f := fun u => u-u^2/2+u^3/3-log (1+u)) hx (by
    intro t ht
    have h := ht.1
    have h0 : 0 < 1+t := by positivity
    have hi := hasDerivAt_id' t
    have hd := ((hi.sub ((hi.pow 2).div_const 2)).add ((hi.pow 3).div_const 3)).sub
      ((hi.const_add 1).log h0.ne')
    refine ⟨_,hd,?_⟩
    norm_num
    field_simp
    nlinarith [pow_nonneg h 3])
  norm_num at hh
  linarith

theorem quartic {x : ℝ} (hx : 0 ≤ x) :
    x-x^2/2+x^3/3-x^4/4 ≤ log (1+x) := by
  have hh := LogBounds.from_derivative
    (f := fun u => log (1+u) - (u-u^2/2+u^3/3-u^4/4)) hx (by
    intro t ht
    have h := ht.1
    have h0 : 0 < 1+t := by positivity
    have hi := hasDerivAt_id' t
    have hd := ((hi.const_add 1).log h0.ne').sub
      (((hi.sub ((hi.pow 2).div_const 2)).add ((hi.pow 3).div_const 3)).sub
        ((hi.pow 4).div_const 4))
    refine ⟨_,hd,?_⟩
    norm_num
    field_simp
    nlinarith [pow_nonneg h 4])
  norm_num at hh
  linarith

theorem C_range : 225/1000 < C ∧ C < 226/1000 := by
  have hh := Box.Cbound_has
  simp only [Box.Has,Box.Cbound] at hh
  push_cast at hh
  unfold C
  constructor <;> linarith

theorem eighteen : (289:ℝ)/100 < log 18 ∧ log 18 < 3 := by
  have hl := _root_.Schrijver.Bound.lt_log
    (by decide +kernel : (289:ℚ)/100 < (Box.automatic 18).lo)
  have hu := _root_.Schrijver.Bound.log_lt
    (by decide +kernel : (Box.automatic 18).hi < 3)
  push_cast at hl hu
  exact ⟨hl,hu⟩

theorem twenty : (299:ℝ)/100 < log 20 ∧ log 20 < 3 := by
  have hl := _root_.Schrijver.Bound.lt_log
    (by decide +kernel : (299:ℚ)/100 < (Box.automatic 20).lo)
  have hu := _root_.Schrijver.Bound.log_lt
    (by decide +kernel : (Box.automatic 20).hi < 3)
  push_cast at hl hu
  exact ⟨hl,hu⟩

theorem nineteen : (19:ℝ)/30 < log (19/10) := by
  have hl := _root_.Schrijver.Bound.lt_log
    (by decide +kernel : (19:ℚ)/30 < (Box.automatic (19/10)).lo)
  push_cast at hl
  exact hl

theorem range18 {d : ℝ} (hd : 18 ≤ d) :
    289/100 < log d ∧ log d ≤ 3+(d-18)/18 := by
  have hp : 0 < d := by linarith
  exact ⟨eighteen.1.trans_le (log_le_log (by norm_num) hd),
    by linarith [tangent hp (by norm_num : (0:ℝ) < 18),eighteen.2]⟩

theorem range20 {d : ℝ} (hd : 20 ≤ d) :
    299/100+(d-20)/d < log d ∧ log d ≤ 3+(d-20)/20 := by
  have hp : 0 < d := by linarith
  have hh : (0:ℝ) < 20 := by norm_num
  exact ⟨by linarith [support hp hh,twenty.1],by linarith [tangent hp hh,twenty.2]⟩

end Schrijver.Est
