import Schrijver.PrevB

/-! # A lower bound for the discrete change of the slopes -/
noncomputable section
namespace Schrijver.Profile
open Real Scalar

theorem gap_id {d a : ℝ} (hp : 0 < a) (hd : d = a+2)
    {v w b c L M : ℝ} (h : d*b = -L-v) (g : a*c = -M-w) :
    d^2*(c-b) = 2*(a*c)-d*(M-L) + (d*v-a*w) + 2*(2*(a*c)-a*w)/a := by
  subst d
  field_simp
  linear_combination -(a+2)*h+(a+2)*g

theorem gap_est {a d x y A V B L : ℝ} (ha : 18 ≤ a) (hd : d = a+2)
    (hy : 289/100 < y) (hi : y/2+38/1000 < B) (hl : L < 6/5)
    (hv : 1/4 < y/2-V) (hA : x/2-A < 1/3)
    (hdiff : 2/d ≤ x-y ∧ x-y ≤ 2/a) :
    x-121/100+5/(2*d) < 2*B - L + (A-V) + 2*(2*B-V)/a := by
  have h0 : 0 < a := by linarith
  have h1 : 0 < d := by linarith
  have h2 : 3/(2*d) ≤ 3/(2*a) := by gcongr; linarith
  have h3 : 2/a+3/(2*a) < 2*(2*B-V)/a := by
    field_simp
    linarith only [hy,hi,hv]
  rw [show 5/(2*d)= (2/d)/2+3/(2*d) by ring]
  linarith only [h2,h3,hi,hl,hv,hA,hdiff.1,hdiff.2]

theorem gap_suffices {d A : ℝ} (hd : 20 ≤ d) (hA : 1/4 < log d/2-A) :
    3/2*A < log d-121/100+5/(2*d) := by
  have hp : 0 < d := by linarith
  have h : 121/100 < (299/100+(d-20)/d)/4+3/8+5/(2*d) := by
    field_simp
    linarith
  linarith only [h,hA,(Est.range20 hd).1]

theorem gap_bound {d : ℕ} (hd : 20 ≤ d) (he : Even d) :
    3/2*(d*alpha d) < (d:ℝ)^2*gap d := by
  let a := d-2
  have ha : 18 ≤ a := by dsimp [a]; omega
  have he' : Even a := (prev_even (by omega) he).2
  have h : 20 ≤ (d:ℝ) := by exact_mod_cast hd
  have h' : 18 ≤ (a:ℝ) := by exact_mod_cast ha
  have hh : (d:ℝ) = (a:ℝ)+2 := by exact_mod_cast (by dsimp [a]; omega : d=a+2)
  have hL : d*(bar a-bar d) < 6/5 := by
    rw [bar_large (by omega : 12 < a),bar_large (by omega : 12 < d),
      show (a:ℝ)+1 = (d:ℝ)-1 by linarith]
    exact proxy_upper h
  have h1 := bounds (by omega : 16 ≤ d) he
  have h2 := bounds (by omega : 16 ≤ a) he'
  rw [gap,gap_id (by linarith : 0 < (a:ℝ)) hh (B_identity d) (B_identity a)]
  exact (gap_suffices h h1.AV).trans
    (gap_est h' hh (Est.range18 h').1 (prev_B ha he') hL h2.AV h1.VA (log_gap h' hh))

end Schrijver.Profile
