import Schrijver.Gain
import Schrijver.Kernel
import Schrijver.Holder

/-! # A logarithmic cost bound using any subset containing the open neighbours -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S N : Finset V} {v i : V}

theorem cost_le (he : EvenDegrees G) {L : ℝ}
    (h : H (deg G v)*F G S ≤ F G (S.erase v)*L) :
    cost G S v + log (H (deg G v)) ≤ log L := by
  have h1 := H_pos (deg G v)
  have h2 := F_pos he S
  have h3 := F_pos he (S.erase v)
  have h4 := pos_of_mul_pos_right ((mul_pos h1 h2).trans_le h) h3.le
  have hh := log_le_log (mul_pos h1 h2) h
  rw [log_mul h1.ne' h2.ne',log_mul h3.ne' h4.ne'] at hh
  rw [cost]
  linarith only [hh]

theorem intensity_full (he : EvenDegrees G) (hi : i ∈ near G S v)
    (hf : Full G S i) : intensity G S v i = 1 := by
  have h1 := q_size hi
  have h2 := size_pos hi
  unfold Full at hf
  obtain ⟨k,hk⟩ := he i
  have h3 : q G S v i = 1 := by omega
  have hp : 1 < (deg G i:ℝ) := by exact_mod_cast (by omega : 1 < deg G i)
  rw [intensity,h3,Port.z,Nat.cast_one,one_mul,div_self (by linarith)]

theorem intensity_formula {a : ℕ} (hi : i ∈ near G S v) (hd : deg G i = a+1) :
    intensity G S v i = Open.Z (a:ℝ) (size G S i) := by
  have h : (q G S v i:ℝ)+size G S i = (a:ℝ)+1+1 := by
    exact_mod_cast (q_size hi).trans (congrArg Nat.succ hd)
  rw [intensity,hd,Port.z,Open.Z,Nat.cast_succ,
    show (q G S v i:ℝ) = a+2-size G S i by linarith,
    show (a:ℝ)+1-(a+2-size G S i) = size G S i-1 by ring,add_sub_cancel_right,mul_comm]

theorem basic_subset (he : EvenDegrees G) (hs : N ⊆ near G S v)
    (hf : ∀ i ∈ near G S v, i ∉ N → Full G S i) :
    H (deg G v)*F G S ≤ F G (S.erase v)*
      mean (fun x => sin x^(deg G v-size G S v)*∏ i ∈ N, rad (intensity G S v i) x) := by
  refine (basic he S v).trans_eq ?_
  congr 2
  funext x
  rw [integrand]
  congr 1
  symm
  refine prod_subset hs (fun i hi hn => ?_)
  rw [intensity_full he hi (hf i hi hn),rad,one_mul,sin_sq_add_cos_sq,sqrt_one]

theorem cost_subset (he : EvenDegrees G) (hs : N ⊆ near G S v)
    (hf : ∀ i ∈ near G S v, i ∉ N → Full G S i) (hn : N.Nonempty) :
    cost G S v + log (H (deg G v)) ≤
      (∑ i ∈ N, log (angular (deg G v-size G S v+N.card) N.card (intensity G S v i))) / N.card := by
  let w := fun x : ℝ => sin x^(deg G v-size G S v)
  let f := fun i => rad (intensity G S v i)
  have hid (i : V) : mom w (f i) N.card =
      angular (deg G v-size G S v+N.card) N.card (intensity G S v i) := by
    unfold mom angular kernel
    rw [Nat.add_sub_cancel]
    rfl
  have hh := holder (w:=w) (f:=f) hn (by unfold w; fun_prop)
    (fun _ hx => pow_pos (sin_pos_of_mem_Ioo hx) _) (fun _ => rad_cont _)
    (fun _ hi x hx => (sin_pos_of_mem_Ioo hx).trans_le (sin_le_rad (intensity_nn (hs hi)) x))
    (fun i hi => by rw [hid]; exact angular_pos (by omega) (intensity_nn (hs hi)))
  simp_rw [hid] at hh
  have hu := cost_le he ((basic_subset he hs hf).trans
    (mul_le_mul_of_nonneg_left hh (F_pos he _).le))
  rwa [log_exp] at hu

theorem all_full_cost (he : EvenDegrees G) (h : Full G S v)
    (hf : ∀ i ∈ near G S v, Full G S i) : cost G S v + log (H (deg G v)) ≤ 0 := by
  have h1 := cost_le he (basic_subset (N:=∅) he (empty_subset _) (fun i hi _ => hf i hi))
  simpa only [show size G S v = deg G v from h,Nat.sub_self,pow_zero,prod_empty,one_mul,
    mean_const,log_one] using h1

end Schrijver.Loop
