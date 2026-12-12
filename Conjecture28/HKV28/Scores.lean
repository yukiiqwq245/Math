import HKV28.KernelPoly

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

/-- Dependence on the parameter at one port. -/
def oneP (z : Port E S → ℂ) (p : Port E S) : ℂ[X] :=
   ∑ a, C ((G.base a:ℂ) * ∏ j ∈ univ.erase p, G.portW π (z j) j a) *
       kerPoly (G.width p) (G.out p a) (G.inc π p a)

def score (z : Port E S → ℂ) (p : Port E S) :=
    (G.oneP π z p).derivative.eval (z p) / G.Z π z

omit [DecidableEq E] in
lemma Z_C (z : Port E S → ℂ) :
    G.Z π z = ∑ a, (G.base a:ℂ) * ∏ p, G.portW π (z p) p a := rfl

lemma oneP_eval (z : Port E S → ℂ) (p : Port E S) (x : ℂ) :
    (G.oneP π z p).eval x = G.Z π (Function.update z p x) := by
  rw [oneP,eval_finsetSum,Z_C]
  apply sum_congr rfl
  intro a _
  have hb : (∏ j ∈ univ.erase p, G.portW π (Function.update z p x j) j a) =
      (∏ j ∈ univ.erase p, G.portW π (z j) j a) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [eval_mul,eval_C,kerPoly_eval,← prod_erase_mul _ _ (mem_univ p),hb,
      Function.update_self,mul_assoc]
  rfl

lemma oneP_eq (z : Port E S → ℂ) (p : Port E S) :
    (G.oneP π z p).eval (z p) = G.Z π z := by rw [oneP_eval,Function.update_eq_self]

lemma oneP_deg (z : Port E S → ℂ) (p : Port E S) :
    (G.oneP π z p).natDegree ≤ G.width p := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  exact (natDegree_C_mul_le _ _).trans (kerPoly_deg _ _ _)

theorem score_bound (h : G.sound) (z : Port E S → ℂ) (hz : ∀ j, ‖z j‖ < 1)
    (p : Port E S) {t : ℝ} (ht : t < 1) (hp : ‖z p‖ ≤ t) :
    ‖G.score π z p‖ ≤ (G.width p:ℝ)/(1-t) := by
  rw [score, ← oneP_eq G π z p]
  refine log_bound _ ?_ (G.oneP_deg π z p) ht hp
  intro x hx
  rw [oneP_eval]
  apply G.Z_disk π h
  intro j
  by_cases hj : j = p
  · simpa [hj]
  · simpa [hj] using hz j

lemma score_num (z : Port E S → ℂ) (p : Port E S) :
    (G.oneP π z p).derivative.eval (z p) =
    ∑ a, ((G.base a:ℂ) * ∏ j ∈ univ.erase p, G.portW π (z j) j a) *
      (kerPoly (G.width p) (G.out p a) (G.inc π p a)).derivative.eval (z p) := by
  simp only [oneP,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C]

omit [DecidableEq E] [DecidableEq S] [Fintype E] [Fintype S] [Fintype A] in
lemma port_diff {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x) (p : Port E S) (a : S → A) :
    DifferentiableAt ℂ (fun z => G.portW π (f z) p a) x :=
  kernel_diff hf _ _ _

omit [DecidableEq E] in
lemma Z_diff (f : ℂ → Port E S → ℂ) {x : ℂ}
    (hf : ∀ p, DifferentiableAt ℂ (fun y => f y p) x) :
    DifferentiableAt ℂ (fun y => G.Z π (f y)) x := by
  simp only [Z_C]
  refine DifferentiableAt.fun_sum fun a _ => ?_
  exact differentiableAt_const _ |>.mul
    (DifferentiableAt.fun_finsetProd fun i _ => G.port_diff π (hf i) i a)

lemma score_diff (h : G.sound) (p : Port E S) (f : ℂ → Port E S → ℂ) {x : ℂ}
    (hf : ∀ j, DifferentiableAt ℂ (fun y => f y j) x) (hx : ∀ j, ‖f x j‖ < 1) :
    DifferentiableAt ℂ (fun y => G.score π (f y) p) x := by
  simp only [score,score_num]
  refine DifferentiableAt.div ?_ (G.Z_diff π f hf) (G.Z_disk π h _ hx)
  refine DifferentiableAt.fun_sum fun a _ => ?_
  refine DifferentiableAt.mul (DifferentiableAt.mul (differentiableAt_const _)
    (DifferentiableAt.fun_finsetProd fun i _ => G.port_diff π (hf i) i a)) ?_
  exact (Polynomial.differentiableAt _).comp x (hf p)

theorem score_congr (σ : Wiring E T) (z : Port E S → ℂ) (u : Port E T → ℂ)
    (p : Port E S) (q : Port E T) (h : G.sound)
    (hz : ∀ j, ‖z j‖ < 1) (hu : ∀ j, ‖u j‖ < 1) (he : z p = u q)
    (hr : ∀ x, G.Z π (Function.update z p x) * G.Z σ u =
              G.Z σ (Function.update u q x) * G.Z π z) :
    G.score π z p = G.score σ u q := by
  have hp : C (G.Z σ u) * G.oneP π z p = C (G.Z π z) * G.oneP σ u q := by
    apply Polynomial.funext
    intro x
    rw [eval_mul,eval_C,oneP_eval,eval_mul,eval_C,oneP_eval,mul_comm,hr,mul_comm]
  have hd := congrArg (fun P : ℂ[X] => P.derivative.eval (z p)) hp
  simp only [derivative_C_mul,eval_mul,eval_C] at hd
  rw [score,score, ← he, div_eq_div_iff (G.Z_disk π h z hz) (G.Z_disk σ h u hu)]
  rwa [mul_comm, mul_comm _ (G.Z π z)]

lemma path_deriv (f : ℂ → Port E S → ℂ) (v : Port E S → ℂ) (x : ℂ)
    (hf : ∀ p, HasDerivAt (fun y => f y p) (v p) x) :
    HasDerivAt (fun y => G.Z π (f y))
       (∑ p, (G.oneP π (f x) p).derivative.eval (f x p) * v p) x := by
  let D := fun a p => (kerPoly (G.width p) (G.out p a) (G.inc π p a)).derivative.eval (f x p)
  let B := fun a => (G.base a:ℂ) *
      (∑ p, ((∏ i ∈ univ.erase p, G.portW π (f x i) i a) • (D a p * v p)))
  have ha (a : S → A) :
      HasDerivAt (fun y => (G.base a:ℂ) * ∏ p, G.portW π (f y p) p a) (B a) x := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_finsetProd
    intro p _
    exact (hasDeriv_kernel _ _ _ _).comp x (hf p)
  have hb : (∑ p, (G.oneP π (f x) p).derivative.eval (f x p) * v p) = ∑ a, B a := by
    simp only [score_num,sum_mul]
    rw [sum_comm]
    simp only [B,D,smul_eq_mul,mul_sum,mul_assoc]
  simp only [Z_C,hb]
  exact HasDerivAt.fun_sum fun a _ => ha a

def complexify {I : Type} (t : I → ℝ) := fun i => (t i:ℂ)

def slopeP (z : Port E S → ℝ) (p : Port E S) := (G.score π (complexify z) p).re

lemma real_deriv (z : ℝ → Port E S → ℝ) (v : Port E S → ℝ)
    (f : ℂ → Port E S → ℂ) (x : ℝ)
    (hf : ∀ p, HasDerivAt (fun y => f y p) (v p:ℂ) (x:ℂ))
    (hz : ∀ y : ℝ, f (y:ℂ) = complexify (z y)) (hp : 0 < G.Z π (z x)) :
    HasDerivAt (fun y => Real.log (G.Z π (z y)))
      (∑ p, G.slopeP π (z x) p * v p) x := by
  have he : (fun y : ℝ => (G.Z π (f (y:ℂ))).re) = (fun y => G.Z π (z y)) := by
    funext y
    rw [hz,show G.Z π (complexify (z y)) = ((G.Z π (z y):ℝ):ℂ) from (G.Z_cast π (z y)).symm,Complex.ofReal_re]
  have h := (G.path_deriv π f (complexify v) (x:ℂ) hf).real_of_complex
  rw [he] at h
  have ha := h.log hp.ne'
  have hb : (∑ p, (G.oneP π (f (x:ℂ)) p).derivative.eval (f (x:ℂ) p) * complexify v p).re /
      G.Z π (z x) = ∑ p, G.slopeP π (z x) p * v p := by
    rw [Complex.re_sum, sum_div,hz]
    apply sum_congr rfl
    intro p _
    rw [slopeP,score,show G.Z π (complexify (z x)) = ((G.Z π (z x):ℝ):ℂ) from
      (G.Z_cast π (z x)).symm,Complex.div_ofReal_re]
    change (_ * (v p:ℂ)).re / _ = _
    rw [Complex.mul_re, Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,div_mul_eq_mul_div]
  rwa [hb] at ha

lemma logZt_deriv [Nonempty A] {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt (fun y => Real.log (G.Zt π y))
        (∑ p, G.slopeP π (fun _ => x) p) x := by
  simpa only [mul_one,Zt] using G.real_deriv π (fun y _ => y) (fun _ => 1) (fun y _ => y) x
    (fun _ => by simpa using hasDerivAt_id' (x:ℂ)) (fun _ => rfl) (G.Zt_pos π hx hx')

lemma logZ_port (z : Port E S → ℝ) (p : Port E S) (x : ℝ)
    (h : 0 < G.Z π (Function.update z p x)) :
    HasDerivAt (fun y => Real.log (G.Z π (Function.update z p y)))
       (G.slopeP π (Function.update z p x) p) x := by
  let v := fun q => if q = p then (1:ℝ) else 0
  have he : ∀ q, HasDerivAt (fun y => Function.update (complexify z) p y q) (v q:ℂ) (x:ℂ) := by
    intro q
    by_cases hq : q = p
    · simpa [hq,v] using hasDerivAt_id' (x:ℂ)
    · simpa [hq,v] using hasDerivAt_const (x:ℂ) (complexify z q)
  have hf (y : ℝ) : Function.update (complexify z) p (y:ℂ) = complexify (Function.update z p y) := by
    funext q
    by_cases hq : q = p <;> simp [complexify,hq]
  simpa only [v,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,if_true] using
    G.real_deriv π (Function.update z p) v (Function.update (complexify z) p) x he hf h

end Net
end HKV
