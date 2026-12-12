import HKV28.Many
import HKV28.Pressure

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

open HKV.Types HKV.Path
namespace Calib
variable {E A S : Type} [Fintype E] [Fintype A] [Fintype S]
    [DecidableEq E] [DecidableEq A] [DecidableEq S] {G : Net E A} (c : Calib G)

lemma vanishing_loss (n : ℕ) : Tendsto
    (fun x : ℝ => Real.log (2*(x+1)^n) / x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have ha : Tendsto (fun x : ℝ => Real.log (x+1)/(x+1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h0 : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hh := (h0.const_div_atTop (Real.log 2)).add
    ((ha.mul ((h0.const_div_atTop 1).const_add 1)).const_mul (n:ℝ))
  simp only [zero_mul,mul_zero,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  field_simp

include c in
theorem rich : G.Rich := by
  intro L δ hδ
  have hD : 0 < (c.D:ℝ) := Nat.cast_pos.mpr c.Dpos
  have ht : Tendsto (fun k : ℕ => (↑(c.D*k):ℝ)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact Tendsto.const_mul_atTop hD tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := exists_nat_gt (2*cost E L/δ)
  have he := ((vanishing_loss (Fintype.card A)).comp ht).eventually (gt_mem_nhds hδ)
  obtain ⟨k,hk,hv⟩ := ((eventually_ge_atTop (m+L+1)).and he).exists
  have hc : 2*cost E L ≤ δ * ((k-L:ℕ):ℝ) := by
    rw [mul_comm δ,← div_le_iff₀ hδ]
    exact hm.le.trans (Nat.cast_le.mpr (by omega))
  have : NeZero (c.D*k) := ⟨(Nat.mul_pos c.Dpos (show 0 < k by omega)).ne'⟩
  let S := Fin (c.D*k)
  have hs : Fintype.card S = c.D*k := Fintype.card_fin _
  obtain ⟨π,hp,hz⟩ := c.abundant hs hc
  have hl := loss_pos A S
  have h1 : 0 < G.Zt π 1 := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hz) hl.le
  have hb : Real.log (loss A S) / sheets S ≤ δ := by
    rw [loss,sheets,hs]
    exact le_of_lt hv
  have hlog := Real.log_nonneg hz
  rw [Real.log_mul hl.ne' h1.ne'] at hlog
  have hn := div_nonneg hlog (sheets_pos S).le
  rw [add_div] at hn
  exact ⟨S,inferInstance,inferInstance,inferInstance,π,hp,h1,by unfold Net.press; linarith only [hb,hn]⟩

end Calib

/-- Grouped count bound for a stable local model and a calibrated rational type. -/
theorem grouped : GroupBound := by
  intro E A fe fa G h c
  classical
  have : Nonempty A := by
    by_contra! hh
    have hz := c.total
    simp only [Fintype.sum_empty] at hz
    exact c.Dpos.ne hz
  exact G.bound_of_rich h c.rich

end HKV
