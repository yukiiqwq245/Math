import Schrijver.Cost
import Schrijver.FullLog

/-! # The contribution of one neighbour to an open-vertex deletion -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}

theorem open_lt (h : ¬Full G S v) : size G S v < deg G v :=
  lt_of_le_of_ne (size_le _ _ _) h

theorem nontrivial_deg (he : EvenDegrees G) (hi : i ∈ near G S v) : 2 ≤ deg G i := by
  have h := size_pos hi
  have h1 := size_le G S i
  obtain ⟨k,hk⟩ := he i
  omega

theorem coeff_full (h : Full G S i) : coeff G S i = beta (deg G i) := by
  unfold Full at h
  rw [coeff,charge,if_pos h]

theorem coeff_open (h : ¬Full G S i) :
    coeff G S i = Open.step (↑(deg G i-1:ℕ)) (size G S i) := by
  unfold Full at h
  rw [coeff,charge,if_neg h]

theorem coeff_open_nn (hi : i ∈ near G S v) (h : ¬Full G S i) : 0 ≤ coeff G S i := by
  rw [coeff_open h]
  exact Open.step_nn (size_pos hi)
    (by exact_mod_cast (by have := open_lt h; omega : size G S i ≤ deg G i - 1))

theorem angular_one {d n : ℕ} : angular d n 1 = H (d-n) := by
  unfold angular H
  congr 1
  funext x
  simp only [Schrijver.Angle.kernel,one_mul,sin_sq_add_cos_sq,sqrt_one,one_pow,mul_one]

def individual (G : SimpleGraph V) (S : Finset V) (v i : V) :=
  log (angular (deg G v) (size G S v) (intensity G S v i)/H (deg G v))/size G S v

theorem open_full_bound (he : EvenDegrees G) (hv : ¬Full G S v) (hi : i ∈ near G S v)
    (hf : Full G S i) (hd : size G S i ≤ size G S v) :
    individual G S v i < coeff G S i := by
  have h1 := nontrivial_deg he hi
  have h2 := open_lt hv
  have h3 := he v
  have h4 := he i
  have hl : deg G i ≤ deg G v-2 ∧ 4 ≤ deg G v := by
    obtain ⟨a,ha⟩ := h3
    obtain ⟨b,hb⟩ := h4
    unfold Full at hf
    omega
  have hn : 1 ≤ size G S v := by unfold Full at hf; omega
  have hp : 0 < (size G S v:ℝ) := by exact_mod_cast hn
  have hh := beta_mono h1 hl.1 h4 (prev_even hl.2 h3).2
  rw [individual,intensity_full he hi hf,angular_one,
    log_div (H_pos _).ne' (H_pos _).ne',coeff_full hf,div_lt_iff₀ hp]
  linarith only [full_log hl.2 h3 hn h2,mul_le_mul_of_nonneg_left hh hp.le]

theorem open_single_bound (he : EvenDegrees G) (hv : ¬Full G S v) (hi : i ∈ near G S v)
    (hd : size G S i ≤ size G S v) :
    let b := term potential (deg G v) (size G S v)/size G S v + coeff G S i
    individual G S v i ≤ b ∧ (2 ≤ size G S v → individual G S v i < b) := by
  have h1 := nontrivial_deg he hi
  have h2 := open_lt hv
  have h3 := size_pos hi
  have h4 : size G S v ≤ deg G v-1 := by omega
  dsimp only
  have hv' : size G S v ≠ deg G v := hv
  rw [term,if_neg hv']
  by_cases hf : Full G S i
  · have hn : 0 ≤ Open.pot (↑(deg G v-1:ℕ)) (size G S v)/size G S v :=
      div_nonneg (Open.pot_nonneg (by exact_mod_cast h4)) (by positivity)
    have hu := open_full_bound he hv hi hf hd
    exact ⟨by linarith,fun _ => by linarith⟩
  · have hi' : size G S i ≤ deg G i - 1 := by have := open_lt hf; omega
    have hd' : deg G v - 1+1 = deg G v := by omega
    have hq := intensity_formula hi (show deg G i = deg G i-1+1 by omega)
    have h := (comparison h3 hd h4 hi').1
    rw [hd'] at h
    rw [individual,hq,coeff_open hf]
    refine ⟨h,fun hn => ?_⟩
    have h' := comparison_strict h3 hd h4 hi' hn
    rwa [hd'] at h'

end Schrijver.Loop
