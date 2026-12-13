import Schrijver.ImproveOne

/-! # The sharper gain contributed by a common neighbour -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle
variable {d a j : ℕ}

theorem angular_one_gain (hj : 1 ≤ j) (hj1 : j = 1) (ha : j < a) (hm : 4 ≤ a) (hd : a ≤ d) :
    change a j - change d j + corr d a*(j:ℝ)/(j+1) + corr d a/4 ≤
      leftPrice d j / (↑(d-j:ℕ):ℝ) + change a j -
      log (angular d (d-j) (localZ a j)/H d)/(↑(d-j:ℕ):ℝ) := by
  obtain ⟨h1,h2⟩ := localZ_range hj ha
  have hn : 1 ≤ d-j := by omega
  have h0 : (0:ℝ) < (↑(d-j:ℕ):ℝ) := by exact_mod_cast hn
  have hl := (log_bound hn (by omega : d-j < d) h1 h2).1
  have hh := Open.sharp_vertex (D:=d-1) hn
  rw [show Open.Z (↑(d-1:ℕ)) (↑(d-j:ℕ)) = localZ d j from rfl,
    ← left_open d (by omega) hj,← change_open (by omega : 1 ≤ d) hj,
    Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hh
  have hc := gain_one hm hd
  subst j
  simp only [Nat.cast_one,mul_one,show (1:ℝ)+1=2 by norm_num]
  rw [sub_div] at hc
  linarith only [hc,hh,div_le_div_of_nonneg_right hl h0.le]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}

theorem active_one_gain (hj : 1 ≤ j) (hj1 : j = 1) (hm : 4 ≤ deg G i) (hv : deg G v = d)
    (hn : size G S v = d-j) (hi : i ∈ near G S v)
    (hs : size G S i = deg G i-j) (hd : deg G i ≤ d) :
    change (deg G i) j - change d j + corr d (deg G i)*(j:ℝ)/(j+1) + corr d (deg G i)/4 ≤
      term potential (deg G v) (size G S v)/size G S v + coeff G S i - individual G S v i := by
  have hp := size_pos hi
  have ha : j < deg G i := by omega
  have ho : ¬Full G S i := by unfold Full; omega
  rw [individual,hv,hn,coeff_open ho,intensity_formula (a:=deg G i-1) hi (by omega),hs,
    ← change_open (by omega : 1 ≤ deg G i) hj]
  exact angular_one_gain hj hj1 ha hm hd

end Schrijver.Loop
