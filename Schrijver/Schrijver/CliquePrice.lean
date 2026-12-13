import Schrijver.FarUpper

/-! # An upper bound on the complete-graph price by one deletion -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}
variable {B W : Finset V} {d : ℕ} {w j : V}

theorem universal_slack (he : EvenDegrees G) (hv : deg G v + 1 = Fintype.card V) :
    -alpha (deg G v) ≤ slack G potential univ := by
  have h1 := all_full_cost he (full_univ G v) (fun i _ => full_univ _ _)
  have h2 := full_subset (N:=∅) he (proxy_above G) (mem_univ v) (full_univ _ _)
    (empty_subset _) (fun i _ _ => ⟨full_univ _ _,by have := deg_lt G i; omega⟩)
  rw [sum_empty,gain] at h2
  have h3 : ∀ i ∈ univ.erase v, size G (univ.erase v) i < deg G i := by
    intro i hi
    have ha := adj_near (full_univ G v) (adj_all_of_deg v hv i (mem_erase.mp hi).1.symm)
    have hb := nontrivial_deg he ha
    rw [size_drop ha,show size G univ i = deg G i from full_univ _ _]
    omega
  have h4 := open_only he (proxy_above G) h3
  have h5 : 0 ≤ slack G potential (univ.erase v) := sub_nonneg.mpr h4
  linarith only [h1,h2,h5]

theorem clique_value (he : Even d) :
    log (F (K (d+1)) univ) = ((d:ℝ)+1)*price d := by
  have h : EvenDegrees (K (d+1)) := fun i => by rw [deg_K,Nat.add_sub_cancel]; exact he
  have hc : CliqueComponents (K (d+1)) := fun _ _ _ hn => by simpa [K,SimpleGraph.top_adj] using hn
  have hh := slack_formula h
  rw [equality_of_cliques h hc,sub_self,slack,budget_univ] at hh
  simp only [deg_K,Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hh
  exact (sub_eq_zero.mp hh).symm

theorem clique_upper (he : Even d) :
    ((d:ℝ)+1)*(price d - potential d) ≤ alpha d := by
  have h : EvenDegrees (K (d+1)) := fun i => by rw [deg_K,Nat.add_sub_cancel]; exact he
  have hh := universal_slack (v:=(0 : Fin (d+1))) h (by simp)
  rw [slack,budget_univ,clique_value he] at hh
  simp only [deg_K,Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hh
  linarith only [hh]

theorem next_upper (he : Even d) (hd : 20 ≤ d) : price d < potential (d-2) := by
  have hd' : (20:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by positivity
  have h1 := Profile.potential_diff hd he
  have h2 := (Profile.bounds (by omega : 16 ≤ d) he).AV
  have h3 := mul_le_mul_of_nonneg_left (clique_upper he) hp.le
  have h4 : 277/100 < log d := (Exterior.range16 (by linarith : (16:ℝ) ≤ d)).1
  by_contra! ht
  have h5 : 0 ≤ price d - potential d := by
    apply sub_nonneg.mpr
    apply le_trans _ ht
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^2 / 2 by positivity)
    linarith only [h1,h4]
  linarith only [h1,h2,h3,h4,mul_nonneg hp.le h5,
    mul_le_mul_of_nonneg_left ht (sq_nonneg (d:ℝ))]

end Schrijver.Loop
