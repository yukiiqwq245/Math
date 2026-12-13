import Schrijver.Live

/-! # Converting the terminal sum to one angular integral -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
  {m : Sys V}

def termFn (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) (x : ℝ) :=
  (∏ i ∈ groups T, 1/(q G S v i:ℝ)) * (sin x^(deg G v-T.card)*|cos x|^T.card)

def terminalFn (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) (x : ℝ) :=
  ∑ T ∈ feasible G S v m, termFn G S v T x

theorem term_cont (G : SimpleGraph V) (S : Finset V) (v : V) (T : Finset (V × V)) :
    Continuous (termFn G S v T) := by unfold termFn; fun_prop

theorem terminal_cont (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) :
    Continuous (terminalFn G S v m) :=
  continuous_finsetSum _ fun _ _ => term_cont _ _ _ _

theorem integral_terms (he : EvenDegrees G) (hm : m ∈ systems G) (S : Finset V) (v : V) :
    Angle.mean (terminalFn G S v m) = Angle.H (deg G v)*terminalSum G S v m := by
  unfold terminalFn
  rw [Angle.mean_sum _ _ (fun _ => term_cont _ _ _ _),terminalSum,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have h := mu_integral (he v) (term_even hm ht) (term_card (mem_feasible.mp ht).1)
  unfold termFn factorT
  rw [Angle.mean_mul,← h]
  ring

def slope (x : ℝ) := |cos x|/sin x

theorem slope_nn {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : 0 ≤ slope x :=
  div_nonneg (abs_nonneg _) (sin_pos_of_mem_Ioo hx).le

theorem terms_eq (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 π) :
    terminalFn G S v m x = sin x ^ deg G v *
      Patterns.mass (feasible G S v m) (values G S v (slope x)) := by
  have hp := sin_pos_of_mem_Ioo hx
  rw [terminalFn,Patterns.mass,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  have hu := (mem_feasible.mp ht).1
  have hi := (mem_terms.mp hu).2
  have hw : (∏ p ∈ T, values G S v (slope x) p) =
      (slope x)^T.card * ∏ i ∈ groups T, 1/(q G S v i:ℝ) := by
    rw [groups,prod_image (show Set.InjOn Prod.fst (↑T : Set (V × V)) from hi),
      ← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by rw [values,mul_one_div]
  rw [hw,termFn,slope,div_pow,show sin x^(deg G v-T.card)=sin x^deg G v/sin x^T.card by
    rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (term_card hu)]]
  ring

end Schrijver.Loop
