import Schrijver.Correction
import Schrijver.OpenGain

/-! # A charge for every edge from the shrinking clique -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle
variable {d a j : ℕ}

theorem angular_corr (hj : 1 ≤ j) (ha : j < a) (hd : a ≤ d) :
    change a j - change d j + corr d a*(j:ℝ)/(j+1) ≤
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
  have hc := corr_bound hj ha hd
  rw [sub_div] at hc
  linarith only [hc,hh,div_le_div_of_nonneg_right hl h0.le]

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}

theorem active_corr (hj : 1 ≤ j) (hv : deg G v = d)
    (hn : size G S v = d-j) (hi : i ∈ near G S v)
    (hs : size G S i = deg G i-j) (hd : deg G i ≤ d) :
    change (deg G i) j - change d j + corr d (deg G i)*(j:ℝ)/(j+1) ≤
      term potential (deg G v) (size G S v)/size G S v + coeff G S i - individual G S v i := by
  have hp := size_pos hi
  have ha : j < deg G i := by omega
  have ho : ¬Full G S i := by unfold Full; omega
  rw [individual,hv,hn,coeff_open ho,intensity_formula (a:=deg G i-1) hi (by omega),hs,
    ← change_open (by omega : 1 ≤ deg G i) hj]
  exact angular_corr hj ha hd

end Schrijver.Loop
