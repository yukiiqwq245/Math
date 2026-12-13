import Schrijver.OpenGain
import Schrijver.OneBound

/-! # Baseline for a full vertex and the one-open exception -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

def opened (G : SimpleGraph V) (S : Finset V) (v : V) :=
  (near G S v).filter (fun i => ¬Full G S i)

@[simp] theorem mem_opened : i ∈ opened G S v ↔ i ∈ near G S v ∧ ¬Full G S i := mem_filter

theorem opened_sub (G : SimpleGraph V) (S : Finset V) (v : V) :
    opened G S v ⊆ near G S v := filter_subset _ _

theorem opened_else (hi : i ∈ near G S v) (hn : i ∉ opened G S v) : Full G S i :=
  Classical.byContradiction (fun h => hn (mem_opened.mpr ⟨hi,h⟩))

theorem single_cost (he : EvenDegrees G) (hf : Full G S v)
    (hn : (opened G S v).card = 1) : cost G S v + log (H (deg G v)) ≤ -log (4/3) := by
  obtain ⟨j,hj⟩ := card_eq_one.mp hn
  have h := mem_opened.mp (show j ∈ opened G S v from hj.symm ▸ mem_singleton_self j)
  have hs : Single G S v j := by
    refine ⟨hf,h.1,?_,?_⟩
    · have h1 := q_size h.1
      have h2 := open_lt h.2
      omega
    · intro i hi hne
      have h1 := q_size hi
      have h2 := opened_else hi (by rw [hj]; exact mt mem_singleton.mp hne)
      unfold Full at h2
      omega
  rw [← log_inv,show ((4:ℝ)/3)⁻¹ = 3/4 by norm_num]
  exact cost_le he (single he hs)

theorem full_lb (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S) (hf : Full G S v) :
    -alpha (deg G v) - (cost G S v + log (H (deg G v))) +
      ∑ i ∈ near G S v, (coeff G S i - beta (deg G v)) ≤ gain G p S v := by
  have h := gain_lb hp hv
  have hn : (near G S v).card = deg G v := hf
  unfold Full at hf
  rw [term, if_pos hf, potential, Profile.h_val (he v)] at h
  rw [alpha,sum_sub_distrib,sum_const,nsmul_eq_mul,hn]
  linarith only [h]

theorem full_charge (he : EvenDegrees G) (hi : i ∈ near G S v)
    (hf : Full G S i) (hd : deg G i ≤ deg G v) :
    0 ≤ coeff G S i - beta (deg G v) := by
  rw [coeff_full hf]
  exact sub_nonneg.mpr (beta_mono (nontrivial_deg he hi) hd (he i) (he v))

theorem full_subset (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S)
    (hf : Full G S v) {N : Finset V} (hs : N ⊆ near G S v)
    (hm : ∀ i ∈ near G S v, i ∉ N → Full G S i ∧ deg G i ≤ deg G v) :
    -alpha (deg G v) - (cost G S v + log (H (deg G v))) +
      ∑ i ∈ N, (coeff G S i - beta (deg G v)) ≤ gain G p S v := by
  refine le_trans (add_le_add le_rfl ?_) (full_lb he hp hv hf)
  exact sum_le_sum_of_subset_of_nonneg hs
    (fun i hi hn => full_charge he hi (hm i hi hn).1 (hm i hi hn).2)

end Schrijver.Loop
