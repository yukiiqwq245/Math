import HKV28.Cover
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate
open Classical

/-! The univariate polynomial at a single port and its logarithmic derivative. -/

def softPoly (a b : Bool) : ℂ[X] :=
    C ((2:ℂ)⁻¹) * (if a = b then 1-X else 1+X)

lemma softPoly_eval (a b : Bool) (z : ℂ) : (softPoly a b).eval z = soft z a b := by
  unfold softPoly soft
  split <;> simp [div_eq_mul_inv,mul_comm]

lemma softPoly_deg (a b : Bool) : (softPoly a b).natDegree ≤ 1 := by
  refine (natDegree_C_mul_le _ _).trans ?_
  split
  · exact (natDegree_sub_le _ _).trans (by simp)
  · exact (natDegree_add_le _ _).trans (by simp)

def kerPoly (d k l : ℕ) : ℂ[X] :=
    ∑ a : Bits d, ∑ b : Bits d, C ((mass k a:ℂ) * (mass l b:ℂ)) * ∏ i, softPoly (a i) (b i)

lemma kerPoly_eval (d k l : ℕ) (z : ℂ) :
    (kerPoly d k l).eval z = kernel d z k l := by
  simp only [kerPoly,kernel,avgK,eval_finsetSum,eval_mul,eval_prod,softPoly_eval,eval_C,
    show ∀ r : ℝ, algebraMap ℝ ℂ r = (r:ℂ) from fun _ => rfl]

lemma kerPoly_deg (d k l : ℕ) : (kerPoly d k l).natDegree ≤ d := by
  unfold kerPoly
  apply natDegree_sum_le_of_forall_le
  intro a _
  apply natDegree_sum_le_of_forall_le
  intro b _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_sum (fun i _ => softPoly_deg (a i) (b i))).trans (by simp)

lemma hasDeriv_kernel (d k l : ℕ) (z : ℂ) :
    HasDerivAt (fun t : ℂ => kernel d t k l) ((kerPoly d k l).derivative.eval z) z := by
  simpa only [kerPoly_eval] using (kerPoly d k l).hasDerivAt z

lemma kernel_diff {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (d k l : ℕ) :
    DifferentiableAt ℂ (fun x => kernel d (f x) k l) z :=
  ((hasDeriv_kernel d k l (f z)).differentiableAt.comp z hf)

lemma log_sum_bound (S : Multiset ℂ) (h : ∀ z ∈ S, 1 ≤ ‖z‖) {t : ℝ} (ht : t < 1)
    {x : ℂ} (hx : ‖x‖ ≤ t) :
    ‖(S.map fun z => 1 / (x-z)).sum‖ ≤ (S.card:ℝ) / (1-t) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons z S ih =>
    have he : 1-t ≤ ‖x-z‖ := by
      have hb := norm_sub_norm_le z x
      rw [norm_sub_rev] at hb
      linarith [h z (Multiset.mem_cons_self _ _)]
    rw [Multiset.map_cons, Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ,add_comm (S.card:ℝ),
      add_div]
    apply (norm_add_le _ _).trans
    apply add_le_add _ (ih fun z' hz' => h z' (Multiset.mem_cons_of_mem hz'))
    rw [norm_div,norm_one]
    exact one_div_le_one_div_of_le (by linarith) he

lemma log_bound (p : ℂ[X]) (h : ∀ z, ‖z‖ < 1 → p.eval z ≠ 0)
    {d : ℕ} (hd : p.natDegree ≤ d) {t : ℝ} (ht : t < 1)
    {x : ℂ} (hx : ‖x‖ ≤ t) :
    ‖p.derivative.eval x / p.eval x‖ ≤ (d:ℝ) / (1-t) := by
  have hx' := h x (hx.trans_lt ht)
  have hp0 : p ≠ 0 := by intro he; simp [he] at hx'
  have hr : ∀ z ∈ p.roots, 1 ≤ ‖z‖ :=
    fun z hz => le_of_not_gt fun hl => h z hl ((mem_roots hp0).mp hz)
  have hs := IsAlgClosed.splits p
  rw [hs.eval_derivative_eq_eval_mul_sum hx',mul_div_cancel_left₀ _ hx']
  refine (log_sum_bound _ hr ht hx).trans ?_
  rw [← hs.natDegree_eq_card_roots]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by linarith)

end HKV
