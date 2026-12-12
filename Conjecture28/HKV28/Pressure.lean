import HKV28.Endpoints
import HKV28.MeanSlope

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate
open Classical

namespace Net
variable {E A S T : Type} [Fintype E] [Fintype A] [Fintype S] [Fintype T]
variable [DecidableEq E] [DecidableEq S] [DecidableEq T]
variable (G : Net E A) (π : Wiring E S)

open HKV.Path

/-- Desired abundance of mostly tree-like covers carrying enough hard mass. -/
def Rich : Prop := ∀ (L : ℕ) (δ : ℝ), 0 < δ →
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (_ : Nonempty T) (σ : Wiring E T),
    sparsity σ L ≤ δ ∧ 0 < G.Zt σ 1 ∧ -δ ≤ G.press σ 1

variable [Nonempty S] [Nonempty T] [Nonempty A] (σ : Wiring E T)
    {t δ : ℝ}

lemma press_compare (h : G.sound) (ht : 0 < t) (h1 : t < 1) (d : ℕ) (hδ : 0 < δ)
    (hx : sparsity π (4*d+3) ≤ δ) (hy : sparsity σ (4*d+3) ≤ δ) :
    |G.press π t - G.press σ t| ≤ G.rateError t d δ := by
  have hb := G.B_nonneg h1
  have he := G.eps_nonneg ht.le h1 d
  have hh := compare_changes (f:=G.press π) (g:=G.press σ) (f':=G.rate π) (g':=G.rate σ)
    ht h1 (fun x hx => G.rate_deriv π hx.1 (hx.2.trans_lt h1))
    (fun x hx => G.rate_deriv σ hx.1 (hx.2.trans_lt h1))
    (show 0 ≤ G.rateError t d δ by unfold rateError; positivity)
    (fun x hu => G.rate_compare π σ h h1 ((abs_of_pos hu.1).trans_le hu.2.le) d hx hy)
  rwa [press_zero,press_zero,sub_sub_sub_cancel_right] at hh

lemma soft_ineq (h : G.sound) (hr : G.Rich) (ht : 0 < t) (h1 : t < 1)
    (d : ℕ) (hδ : 0 < δ) :
    G.logSoft t ≤ G.press (identityW E Unit) t +
      δ*defect (identityW E Unit) (4*d+3) + G.rateError t d δ + δ := by
  obtain ⟨V,fv,dv,nv,ρ,hρ,hp⟩ := G.thin_cover h ht h1 (4*d+3) hδ hδ
  obtain ⟨W,fw,dw,nw,τ,hτ,hz,hq⟩ := hr (4*d+3) δ hδ
  have hi := (abs_le.mp (G.press_compare ρ τ h ht h1 d hδ hρ hτ)).1
  have hc := G.press_lower τ ht h1 hz
  linarith only [hp,hq,hi,hc]

lemma soft_bound (h : G.sound) (hr : G.Rich) (ht : 0 < t) (h1 : t < 1) :
    G.logSoft t ≤ G.press (identityW E Unit) t := by
  have ha (d : ℕ) : G.logSoft t ≤
      G.press (identityW E Unit) t + (Fintype.card E:ℝ)*G.eps t d := by
    let f (δ : ℝ) := G.press (identityW E Unit) t +
      δ*defect (identityW E Unit) (4*d+3) + G.rateError t d δ + δ
    have hc : Continuous f := by unfold f rateError; fun_prop
    have hh : G.logSoft t ≤ f 0 := by
      apply ge_of_tendsto (hc.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0))
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact G.soft_ineq h hr ht h1 d hδ
    simpa [f,rateError] using hh
  have hh := (G.eps_zero ht h1).const_mul (Fintype.card E:ℝ)
  have hv := hh.const_add (G.press (identityW E Unit) t)
  simpa only [mul_zero,add_zero] using ge_of_tendsto hv (Eventually.of_forall ha)

theorem bound_of_rich (h : G.sound) (hr : G.Rich) : 1 ≤ G.hard := by
  have he : Tendsto (fun t : ℝ => Real.exp (G.logSoft t)) (𝓝[<] 1) (𝓝 1) := by
    have he : ContinuousAt (fun t : ℝ => Real.exp (G.logSoft t)) 1 := by
      unfold logSoft
      fun_prop (disch := norm_num)
    have hz : Real.exp (G.logSoft 1) = 1 := by norm_num [logSoft]
    simpa only [hz] using (he.continuousWithinAt (s:=Set.Iio (1:ℝ))).tendsto
  rw [← G.Zt_one]
  apply le_of_tendsto_of_tendsto he ((G.Zt_cts _).continuousWithinAt.tendsto)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h1 ht
  have hh := G.soft_bound h hr ht h1
  rw [press,sheets_one,div_one] at hh
  exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (G.Zt_pos _ (le_of_lt ht) h1))

end Net
end HKV
