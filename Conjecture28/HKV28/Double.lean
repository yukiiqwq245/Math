import HKV28.Cover
import HKV28.Trace

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! Crossing both copies of a port carries the whole count, not independent bits. -/
variable {E S A : Type}

def toggle (b : Bool) (p : Prop) [Decidable p] : Bool := if p then !b else b

@[simp] lemma toggle_twice (b : Bool) (p : Prop) [Decidable p] :
    toggle (toggle b p) p = b := by by_cases h : p <;> simp [toggle,h]

variable [DecidableEq E] [DecidableEq S]

def cross (π : Wiring E S) (U : Finset (Port E S)) : Wiring E (S × Bool) :=
  fun e =>
  { toFun := fun x => (π e x.1,toggle x.2 ((e,x.1) ∈ U))
    invFun := fun y => ((π e).symm y.1,toggle y.2 ((e,(π e).symm y.1) ∈ U))
    left_inv := by rintro ⟨s,b⟩; simp
    right_inv := by rintro ⟨s,b⟩; simp }

@[simp] lemma cross_apply (π : Wiring E S) (U : Finset (Port E S)) (e : E) (s : S) (b : Bool) :
    cross π U e (s,b) = (π e s,toggle b ((e,s) ∈ U)) := rfl

@[simp] lemma cross_symm (π : Wiring E S) (U : Finset (Port E S)) (e : E) (s : S) (b : Bool) :
    (cross π U e).symm (s,b) = ((π e).symm s,toggle b ((e,(π e).symm s) ∈ U)) := rfl

def twoStates (S A : Type) : (S × Bool → A) ≃ ((S → A) × (S → A)) where
  toFun f := (fun i => f (i,true),fun i => f (i,false))
  invFun a := fun x => if x.2 then a.1 x.1 else a.2 x.1
  left_inv f := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv _ := rfl

def upPort (p : Port E S) (b : Bool) : Port E (S × Bool) := (p.1,p.2,b)

variable [Fintype E] [Fintype S] [Fintype A]

omit [DecidableEq E] [DecidableEq S] in
lemma double_prod {R : Type} [CommMonoid R] (f : Port E (S × Bool) → R) :
    ∏ p, f p = ∏ p : Port E S, f (upPort p true) * f (upPort p false) := by
  rw [← (Equiv.prodAssoc E S Bool).prod_comp f, Fintype.prod_prod_type]
  simp_rw [Fintype.prod_bool]
  rfl

namespace Net
variable (G : Net E A) (π : Wiring E S)

def skew (t : ℝ) (p : Port E S) (a b : S → A) :=
    kernel (G.width p) t (G.out p a) (G.inc π p b)

def twoPorts (t : ℝ) (U : Finset (Port E S)) (a b : S → A) (p : Port E S) :=
  if p ∈ U then G.skew π t p a b * G.skew π t p b a
  else G.portW π t p a * G.portW π t p b

omit [Fintype E] [Fintype S] [Fintype A] in
lemma pair_at (t : ℝ) (U : Finset (Port E S)) (a b : S → A) (p : Port E S) :
    G.portW (cross π U) t (upPort p true) ((twoStates S A).symm (a,b)) *
    G.portW (cross π U) t (upPort p false) ((twoStates S A).symm (a,b)) =
      G.twoPorts π t U a b p := by
  rcases p with ⟨e,i⟩
  by_cases h : (e,i) ∈ U <;>
    simp [portW,inc,out,width,upPort,twoStates,cross_apply,toggle,h,twoPorts,skew]

omit [DecidableEq E] [DecidableEq S] [Fintype E] [Fintype A] in
lemma base_pair (a b : S → A) : G.base ((twoStates S A).symm (a,b)) = G.base a * G.base b := by
  simp [base,Fintype.prod_prod_type,twoStates,prod_mul_distrib]

lemma Zt_pair (t : ℝ) (U : Finset (Port E S)) :
    G.Zt (cross π U) t =
      ∑ a, ∑ b, G.base a * G.base b * ∏ p, G.twoPorts π t U a b p := by
  rw [Zt,Z_real,← (twoStates S A).symm.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [base_pair,double_prod]
  simp_rw [pair_at]

lemma Zt_parallel (t : ℝ) : G.Zt (cross π ∅) t = (G.Zt π t)^2 := by
  rw [Zt_pair,Zt,Z_real,pow_two,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [twoPorts,notMem_empty,if_false,prod_mul_distrib]
  ring

lemma Zt_off (t : ℝ) (p : Port E S) :
    G.Zt π t = ∑ a, G.cutW π t p a * G.portW π t p a := by
  rw [Zt,Z_real]
  apply sum_congr rfl
  intro a _
  rw [← prod_erase_mul _ _ (mem_univ p),cutW,mul_assoc]

lemma Zt_single (t : ℝ) (p : Port E S) :
    G.Zt (cross π {p}) t = ∑ a, ∑ b, G.cutW π t p a * G.cutW π t p b *
        (G.skew π t p a b * G.skew π t p b a) := by
  rw [Zt_pair]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have he : (∏ q ∈ univ.erase p, G.twoPorts π t {p} a b q) =
      ∏ q ∈ univ.erase p, G.portW π t q a * G.portW π t q b := by
    apply prod_congr rfl
    intro q hq
    simp only [twoPorts,mem_singleton,if_neg (mem_erase.mp hq).1]
  rw [← prod_erase_mul _ _ (mem_univ p),he,prod_mul_distrib,
    twoPorts, if_pos (mem_singleton_self p),cutW,cutW]
  ring

theorem single_switch [Nonempty A] (h : G.sound) (p : Port E S) {t : ℝ}
    (ht : 0 < t) (hu : t < 1) : G.Zt (cross π {p}) t ≤ G.Zt π t ^ 2 := by
  rw [Zt_single,Zt_off G π t p]
  exact trace_switch (G.width p) (G.out p) (G.inc π p) (G.cutW π t p) (kernel (G.width p) t)
    (G.out_le p) (G.inc_le π p) (G.cut_anti π h p ht hu) (kernel_anti ht.le hu _)

end Net
end HKV
