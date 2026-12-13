import Schrijver.ProxyGap
import Schrijver.RFall

/-! # Comparing an open vertex with a full neighbour -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar Wallis

theorem log18_tight {x : ℝ} (hx : 18 ≤ x) : log x < 29/10+(x-18)/18 := by
  have ht := _root_.Schrijver.Bound.log_lt
    (by decide +kernel : (Box.automatic 18).hi < 29/10)
  push_cast at ht
  linarith [Est.tangent (by linarith : 0 < x) (by norm_num : (0:ℝ) < 18)]

theorem prev_B {a : ℕ} (ha : 18 ≤ a) (he : Even a) :
    log a/2+38/1000 < (a:ℝ)*beta a := by
  have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
  have hp : 0 < (a:ℝ) := by linarith
  have hl : (3*log a-2)/(2*(a:ℝ)) < 187/1000 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [log18_tight h]
  linarith only [hl,lower_B ha he,Est.C_range.1]

theorem B_pos {a : ℕ} (ha : 18 ≤ a) (he : Even a) : 0 < beta a := by
  have h : 18 ≤ (a:ℝ) := by exact_mod_cast ha
  have hh : 0 < (a:ℝ)*beta a := by linarith [prev_B ha he,(Est.range18 h).1]
  exact pos_of_mul_pos_right hh (by positivity)

theorem log_gap {d a : ℝ} (ha : 18 ≤ a) (hd : d = a+2) :
    2/d ≤ log d-log a ∧ log d-log a ≤ 2/a := by
  have hp : 0 < d := by linarith
  have hq : 0 < a := by linarith
  simpa only [show d-a=2 by linarith] using And.intro (Est.support hp hq) (Est.tangent hp hq)

theorem open_full {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
    -2*C-log (h d:ℝ) < ((d:ℝ)-1)*beta (d-2) := by
  have hx : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha : 18 ≤ d-2 := by omega
  have ha' : 18 ≤ (↑(d-2:ℕ):ℝ) := by exact_mod_cast ha
  have hh : (d:ℝ) = ↑(d-2:ℕ)+2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring
  have he' := (prev_even (by omega) he).2
  have hb : (d:ℝ)-1 = ↑(d-2:ℕ)+1 := by linarith
  have hw := (wallis (by omega : 1 ≤ d)).1
  rw [even_chi he] at hw
  have hu : 1/(4*(d:ℝ)) ≤ 1/(4*20) := by gcongr
  have hv : 2/(↑(d-2:ℕ):ℝ) ≤ 2/18 := by gcongr
  rw [hb]
  linarith only [hw,hu,hv,Est.C_range.1,prev_B ha he',B_pos ha he',(log_gap ha' hh).2]

end Schrijver.Profile
