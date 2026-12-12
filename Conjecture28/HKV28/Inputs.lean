import HKV28.StarStable
import HKV28.Normalize

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

namespace Net

variable {E A : Type} [Fintype E] [Fintype A] (G : Net E A)

/-- Two sets of variables, with the incoming count uncomplemented. -/
def valAt (z u : E → ℂ) :=
  ∑ a, (G.w a:ℂ) * ∏ e, z e ^ G.x e a * u e ^ (G.q e - G.y e a)

def avoids (H : ℂ → Prop) :=
  ∀ z u : E → ℂ, (∀ e, H (z e)) → (∀ e, H (u e)) → G.valAt z u ≠ 0

def sound := G.avoids Up ∧ G.avoids Rt

end Net

namespace Model

variable {n : ℕ} (r s : ℕ) (C : Table n (r+s))

def globalDen : ℂ := (normJ r s : ℂ)^(2*n) * ∏ e : Cell n, (adjust r s (cap r s C e):ℂ)

lemma globalDen_ne : globalDen r s C ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (J_pos _ _).ne'))
    (prod_ne_zero_iff.mpr fun _ _ => Complex.ofReal_ne_zero.mpr (adjust_pos _ _ _).ne')

def listTerm (r s : ℕ) {D : Sq n ℕ} (z : Cell n → ℂ) (a : Profile r D) :=
    ∏ i, starVal s (fun j => z (i,j)) (a i)

lemma listTerm_sum (r s : ℕ) (D : Sq n ℕ) (z : Cell n → ℂ) :
    (∑ a : Profile r D, listTerm r s z a) =
      ∏ i, ∑ x : Star r (D i), starVal s (fun j => z (i,j)) x := by
  rw [Fintype.prod_sum]; rfl

lemma listTerm_eq (r s : ℕ) {D : Sq n ℕ} (z : Cell n → ℂ) (a : Profile r D) :
    listTerm r s z a = ∏ i, ∏ j, (loc r (D i j) (loads a i j):ℂ) * z (i,j) ^ shifts s a i j := rfl

lemma val_elem (a : State r s C.val) (z u : Cell n → ℂ) :
    (weight r s C a:ℂ) *
      (∏ e, z e ^ X r s C e a * u e ^ (q r s C e - Y r s C e a)) =
      listTerm r s z a.1 * listTerm s r (fun e => u (e.2,e.1)) a.2 / globalDen r s C := by
  have hb (i j) : q r s C (i,j) - Y r s C (i,j) a = shifts r a.2 j i :=
    Nat.sub_sub_self (bcol r s C (i,j) a.2)
  rw [weight_prod,listTerm_eq,listTerm_eq, globalDen,Fintype.prod_prod_type,
    Fintype.prod_prod_type]
  rw [prod_comm (f:=fun i j => (loc s (trans C.val i j) (loads a.2 i j):ℂ) * u (j,i) ^ shifts r a.2 i j)]
  simp only [hb, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_prod,Complex.ofReal_mul,
    X,cap,trans,prod_mul_distrib,prod_div_distrib]
  ring

lemma val_eq (z u : Cell n → ℂ) :
    (G r s C).valAt z u =
       ((∏ i, ∑ x : Star r (C.val i), starVal s (fun j => z (i,j)) x) *
        (∏ j, ∑ y : Star s (trans C.val j), starVal r (fun i => u (i,j)) y)) /
           globalDen r s C := by
  change (∑ a : State r s C.val, (weight r s C a:ℂ) *
      (∏ e, z e ^ X r s C e a * u e ^ (q r s C e - Y r s C e a))) = _
  simp_rw [val_elem]
  rw [← sum_div,Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,listTerm_sum]

theorem sound : (G r s C).sound := by
  constructor
  · intro z u hz hu
    rw [val_eq]
    apply div_ne_zero _ (globalDen_ne r s C)
    exact mul_ne_zero
      (prod_ne_zero_iff.mpr fun i _ => star_stable (hrow r s C i) _ fun _ => hz _)
      (prod_ne_zero_iff.mpr fun j _ => star_stable (hcol r s C j) _ fun _ => hu _)
  · intro z u hz hu
    rw [val_eq]
    apply div_ne_zero _ (globalDen_ne r s C)
    exact mul_ne_zero
      (prod_ne_zero_iff.mpr fun i _ => star_right (hrow r s C i) _ fun _ => hz _)
      (prod_ne_zero_iff.mpr fun j _ => star_right (hcol r s C j) _ fun _ => hu _)

end Model

/-- Abstract grouped count bound, only for the entropy-cancelling inputs required here. -/
def GroupBound :=
  ∀ {E A : Type} [Fintype E] [Fintype A] (G : Net E A), G.sound → Calib G → 1 ≤ G.hard

lemma permanent_of_groupBound (hs : GroupBound) {n r s} (A : Sq n ℝ)
    (hA : ∀ i j, 0 ≤ A i j) : F (r+s) A ≤ F r A * F s A :=
  conjecture28_of_hard A hA fun C =>
    hs (Model.G r s C) (Model.sound r s C) (Model.calibrated r s C)

end HKV
