import HKV28.Apolar
import HKV28.Closure

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! Prescribing all but one of the polarized bits. -/
variable {d : ℕ}

def pin1 (b c : Bool) (t : ℝ) : ℂ :=
  if b = c then 1 else if b then -Complex.I*t else Complex.I*t
def pinVal (b : Bool) (t : ℝ) : ℂ := if b then Complex.I/t else Complex.I*t
def pinFac (b : Bool) (t : ℝ) : ℂ := if b then -Complex.I*t else 1
def pin (s u : Bits d) (t : ℝ) := ∏ i, pin1 (s i) (u i) t
def scaleP (s : Bits d) (t : ℝ) := ∏ i, pinFac (s i) t

lemma pin_val_up (b : Bool) {t : ℝ} (ht : 0 < t) : Up (pinVal b t) := by
  cases b
  · simpa [Up,pinVal]
  · simpa [Up,pinVal,Complex.div_ofReal_im] using (one_div_pos.mpr ht)

lemma scaleP_ne (s : Bits d) {t : ℝ} (ht : 0 < t) : scaleP s t ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold pinFac
  split
  · exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht.ne')
  · exact one_ne_zero

lemma pin1_eq (b c : Bool) {t : ℝ} (ht : 0 < t) :
    pin1 b c t = pinFac b t * pinVal b t ^ c.toNat := by
  have h : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  cases b <;> cases c <;> simp [pin1,pinVal,pinFac]
  field_simp
  simp

lemma pin_zero (s u : Bits d) : pin s u 0 = if u = s then 1 else 0 := by
  split
  · next h => subst u; simp [pin,pin1]
  · next h =>
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
    exact prod_eq_zero (mem_univ i) (by simp [pin1,Ne.symm hi])

lemma pin_cont (s u : Bits d) : Continuous (pin s u) := by
  unfold pin
  apply continuous_finsetProd
  intro i _
  change Continuous (fun t => pin1 (s i) (u i) t)
  cases s i <;> cases u i <;> simp [pin1] <;> fun_prop

def bitVars (s : Bits d) (t : ℝ) (x : ℂ) : Fin (d+1) → ℂ :=
  Fin.cons x (fun i => pinVal (s i) t)

lemma bitVars_up (s : Bits d) {t : ℝ} (ht : 0 < t) (x : ℂ) (hx : Up x) :
    ∀ i, Up (bitVars s t x i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [bitVars]
  · simpa only [bitVars,Fin.cons_succ] using pin_val_up (s j) ht

def bitP (s : Bits d) (k : ℕ) (b : Bool) (t : ℝ) :=
  ∑ y : Bits d, (mass k (bcons b y):ℂ) * pin s y t

lemma bitP_cont (s : Bits d) (k : ℕ) (b : Bool) : Continuous (bitP s k b) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (pin_cont s y)

lemma bitP_zero (s : Bits d) (k : ℕ) (b : Bool) :
    bitP s k b 0 = (mass k (bcons b s) : ℂ) := by simp [bitP,pin_zero]

lemma bitP_eq (s : Bits d) (k : ℕ) {t : ℝ} (ht : 0 < t) (x : ℂ) :
    (∑ b : Bool, bitP s k b t * x ^ b.toNat) =
      scaleP s t * pol k (bitVars s t x) := by
  rw [pol,← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [bitP,sum_mul,mul_sum]
  apply sum_congr rfl
  intro y _
  change _ = scaleP s t * ((mass k (bcons b y) : ℂ) *
    ∏ i, bitVars s t x i ^ (bcons b y i).toNat)
  rw [Fin.prod_univ_succ]
  simp only [pin,scaleP,bitVars,Fin.cons_zero,Fin.cons_succ,bcons_zero,bcons_succ,
    pin1_eq _ _ ht,prod_mul_distrib]
  ring

variable {A : Type} [Fintype A]

def Bi (k l : A → ℕ) (w : A → ℂ) :=
  ∀ x y : ℂ, Up x → Up y → (∑ a, w a * x ^ k a * y ^ l a) ≠ 0

lemma bi_lim (k l : A → ℕ) {p : ℝ → A → ℂ}
    (hs : ∀ t, 0 < t → Bi k l (p t))
    (hc : ∀ a, Continuous (fun t => p t a)) (h0 : ∑ a, p 0 a ≠ 0) :
    Bi k l (p 0) := by
  let K := fun b : Bool => if b then k else l
  have hi (w : A → ℂ) (z : Bool → ℂ) : polyVal K w z =
      ∑ a, w a * (z true)^k a * (z false)^l a := by
    simp only [K,polyVal,Fintype.prod_bool,if_true,Bool.false_eq_true,if_false,mul_assoc]
  have ht : Stable K (p 0) := by
    apply stable_lim (l:=𝓝[>] (0:ℝ)) K (u:=p)
    · refine eventually_mem_nhdsWithin.mono ?_
      intro t h x hx
      rw [hi]
      exact hs t h _ _ (hx true) (hx false)
    · intro a
      exact (hc a).continuousAt.continuousWithinAt
    · simpa [polyVal] using h0
  intro x y hx hy
  have hh := ht (fun b => if b then x else y) (by intro b; cases b <;> simp [hx,hy])
  simpa only [hi,if_true,Bool.false_eq_true,if_false] using hh

def pinPair (k l : A → ℕ) (w : A → ℂ) (s u : Bits d) (t : ℝ) (b : Bool × Bool) :=
  ∑ a, w a * bitP s (k a) b.1 t * bitP u (l a) b.2 t

lemma pinPair_cont (k l : A → ℕ) (w : A → ℂ) (s u : Bits d) (b : Bool × Bool) :
    Continuous fun t => pinPair k l w s u t b :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_const.mul (bitP_cont _ _ _)).mul (bitP_cont _ _ _)

lemma pinPair_bi (k l : A → ℕ) (w : A → ℂ) (s u : Bits d)
    (hk : ∀ a, k a ≤ d+1) (hl : ∀ a, l a ≤ d+1) (h : Bi k l w)
    (t : ℝ) (ht : 0 < t) :
    Bi (fun b => b.1.toNat) (fun b => b.2.toNat) (pinPair k l w s u t) := by
  intro x y hx hy
  have hp := polar_pair up_polar (d+1) w k l hk hl h _ _
    (bitVars_up s ht x hx) (bitVars_up u ht y hy)
  have hn := mul_ne_zero (mul_ne_zero (scaleP_ne s ht) (scaleP_ne u ht)) hp
  refine ne_of_eq_of_ne ?_ hn
  simp only [pinPair,sum_mul]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  have he : scaleP s t * scaleP u t *
      (w a * pol (k a) (bitVars s t x) * pol (l a) (bitVars u t y)) =
      w a * (scaleP s t * pol (k a) (bitVars s t x)) *
        (scaleP u t * pol (l a) (bitVars u t y)) := by ring
  rw [he,← bitP_eq _ _ ht,← bitP_eq _ _ ht,mul_sum _ _ (w a),sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  ring

end HKV
