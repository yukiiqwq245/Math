import Schrijver.PartialQ

/-! # The favourable difference of angular costs -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle
variable {d a j : ℕ}

def localZ (a j : ℕ) := Open.Z (↑(a-1:ℕ)) (↑(a-j:ℕ))

theorem localZ_eq (hj : 1 ≤ j) (ha : j < a) :
    localZ a j = ((a:ℝ)-j-1)/(((a:ℝ)-1)*(j+1)) := by
  rw [localZ,Open.Z,Nat.cast_sub ha.le,Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one,
    show (a:ℝ)-1+2-(a-j)=j+1 by ring]

theorem localZ_range (hj : 1 ≤ j) (ha : j < a) :
    0 ≤ localZ a j ∧ localZ a j < 1 := by
  have h1 : (1:ℝ) ≤ (↑(a-j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ a-j)
  have h2 : (↑(a-j:ℕ):ℝ) ≤ (↑(a-1:ℕ):ℝ) := by exact_mod_cast (by omega : a-j ≤ a-1)
  exact ⟨Open.Z_nn h1 h2,(Open.Z_le_half h1 h2).trans_lt (by norm_num)⟩

theorem corr_nn (ha : 2 ≤ a) (hd : a ≤ d) : 0 ≤ corr d a := by
  have h1 : (2:ℝ) ≤ a := by exact_mod_cast ha
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd))
    (mul_nonneg (by positivity) (by linarith))

theorem localZ_gap (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
    (localZ d j - localZ a j)/(2*((d:ℝ)-1)) = corr d a*(j:ℝ)/(j+1) := by
  have hp : (1:ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hq : (1:ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have h1 := sub_pos.mpr hp
  have h2 := sub_pos.mpr hq
  rw [localZ_eq hj (by omega : j < d),localZ_eq hj ha,corr]
  field_simp
  ring

theorem g_incr {x y : ℝ} (hx : 0 ≤ x) (hy : y < 1) (hh : x ≤ y) :
    (y-x)/2 ≤ Open.G y - Open.G x := by
  have hp := sub_pos.mpr (hh.trans_lt hy)
  have hm := (le_div_iff₀ hp).mpr (show (y-x)*(1-x) ≤ y-x by
    linarith only [mul_nonneg (sub_nonneg.mpr hh) hx])
  linarith only [hm.trans (Open.support hy (hh.trans_lt hy))]

theorem corr_bound (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
    corr d a*(j:ℝ)/(j+1) ≤
      (Open.G (↑(d-j:ℕ)*localZ d j/((d:ℝ)-1)) -
       Open.G (↑(d-j:ℕ)*localZ a j/((d:ℝ)-1)))/(↑(d-j:ℕ):ℝ) := by
  obtain ⟨ha0,ha1⟩ := localZ_range hj ha
  obtain ⟨hd0,hd1⟩ := localZ_range hj (by omega : j < d)
  have hn : (1:ℝ) ≤ (↑(d-j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ d-j)
  have hn0 : (0:ℝ) < (↑(d-j:ℕ):ℝ) := by linarith
  have hn1 : (↑(d-j:ℕ):ℝ) ≤ (d:ℝ)-1 := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast (by omega : d-j ≤ d-1)
  have hp : 0 < (d:ℝ)-1 := hn0.trans_le hn1
  have hdiff : localZ a j ≤ localZ d j := by
    have hx := corr_nn (by omega : 2 ≤ a) hd
    have hz : 0 ≤ (localZ d j - localZ a j)/(2*((d:ℝ)-1)) := by
      rw [localZ_gap hj ha hd]
      positivity
    rw [le_div_iff₀ (by positivity),zero_mul] at hz
    exact sub_nonneg.mp hz
  have hu := (Open.scale_le hn hn1 hd0).trans_lt hd1
  have h := g_incr (show 0 ≤ (↑(d-j:ℕ):ℝ)*localZ a j/((d:ℝ)-1) by positivity) hu
    (by gcongr)
  rw [← localZ_gap hj ha hd,le_div_iff₀ hn0]
  refine le_trans (le_of_eq ?_) h
  field_simp

end Schrijver.Loop
