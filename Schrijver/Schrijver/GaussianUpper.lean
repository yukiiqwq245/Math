import Schrijver.CenterFormula
import Schrijver.Wallis

/-! # A sharp Gaussian majorant with no multidimensional determinant -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {c t : ℝ}

theorem cos_bell {t : ℝ} (h : |t| < π/2) : cos t ≤ exp (-(1/2:ℝ) * t^2) := by
  have hl := node_log (c:=1) (x:=t) zero_le_one le_rfl (abs_lt.mp h)
  have hp : 0 ≤ node 1 (sin t ^ 2) := by
    norm_num [node]
    positivity
  rw [← Real.log_le_log_iff (cos_pos_of_mem_Ioo (abs_lt.mp h)) (exp_pos _),log_exp]
  linarith only [hl,hp]

theorem point_upper (S : Finset V) (x : V → ℝ) :
    localMass ⊤ (1/2) S x ≤ exp (-((S.card:ℝ)/2) * (∑ i ∈ S, x i ^ 2)) := by
  rw [localMass]
  split
  · rename_i h
    have hh : form ⊤ S x ≤ exp (-(1/2:ℝ) * (∑ a ∈ web S, (x a.1-x a.2)^2)) := by
      rw [complete_form,mul_sum,exp_sum]
      exact prod_le_prod (fun _ ha => (short_cos h (mem_web ha).1 (mem_web ha).2.1).le)
        (fun _ ha => cos_bell (h _ (mem_web ha).1 _ (mem_web ha).2.1))
    refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    linarith only [variance_identity S x]
  · exact (exp_pos _).le

def baseLog (m : ℝ) := (1-m/2)*log m - (m-1)*Wallis.C
def scale (m : ℝ) := exp (baseLog m)

theorem scale_pos (m : ℝ) : 0 < scale m := exp_pos _

theorem scale_identity (hm : 0 < m) : width ((m:ℝ)/2) ^ m =
    width (1/2) / m * scale m := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h : 0 < (m:ℝ)/2 := by positivity
  have h2 : (0:ℝ) < 1/2 := by norm_num
  have hn := width_pos h
  have ht := width_pos h2
  apply Real.log_injOn_pos (pow_pos hn _) (mul_pos (div_pos ht hp) (scale_pos _))
  rw [log_pow,width_log h,log_mul (by positivity) (scale_pos _).ne',
    log_div ht.ne' hp.ne',width_log h2,scale,log_exp,baseLog,Wallis.C,
    log_div hp.ne' two_ne_zero,log_div one_ne_zero two_ne_zero,log_one,
    log_div pi_pos.ne' two_ne_zero]
  ring

theorem J_upper (hi : i ∈ S) : J ⊤ S i ≤ scale S.card := by
  have hs := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have hn : 0 < (S.card:ℝ)/2 := by positivity
  have hh := integral_mono (full_integrable ⊤ (by norm_num : (0:ℝ) < 1/2) hs)
    (tensor_integrable S hn) (point_upper S)
  rw [center_formula ⊤ hi (by norm_num),tensor_bell,scale_identity hs] at hh
  exact le_of_mul_le_mul_left hh
    (div_pos (width_pos (by norm_num)) (Nat.cast_pos.mpr hs))

end Schrijver.Circular
