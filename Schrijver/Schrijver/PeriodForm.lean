import Schrijver.Rotation
import Schrijver.CenterFormula

/-! # Periodic signed and absolute cosine products -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


theorem form_congr (G : SimpleGraph V) (hh : ∀ i ∈ S, x i = y i) :
    form G S x = form G S y :=
  form_translate (t:=0) G (fun i hi => by rw [hh i hi,add_zero])

theorem form_update (G : SimpleGraph V) (hi : i ∉ S) (x : V → ℝ) (t : ℝ) :
    form G S (Function.update x i t) = form G S x :=
  form_congr _ fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _

theorem form_pin (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) (t : ℝ) :
    form G S (Function.update x i t) =
    (∏ j ∈ (S.erase i).filter (G.Adj i), cos (t-x j)) * form G (S.erase i) x := by
  have he := form_insert G (Function.update x i t) (notMem_erase i S)
  rw [insert_erase hi,form_update G (notMem_erase _ _)] at he
  rw [he,prod_filter]
  congr 1
  exact prod_congr rfl fun j hj => by
    rw [arc,Function.update_self,Function.update_of_ne (mem_erase.mp hj).1]

theorem form_period (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) (t : ℝ) :
    form G S (Function.update x i (t+π)) =
      (-1:ℝ)^((S.erase i).filter (G.Adj i)).card * form G S (Function.update x i t) := by
  have h (j : V) : cos (t+π-x j) = -1*cos (t-x j) := by
    rw [add_sub_right_comm,cos_add_pi,neg_one_mul]
  rw [form_pin G hi,form_pin G hi]
  simp_rw [h]
  rw [prod_mul_distrib,prod_const,mul_assoc]

theorem absolute_circle (G : SimpleGraph V) (S : Finset V) :
    CircleFun (fun x => |form G S x|) := by
  refine ⟨(form_continuous G S).abs.measurable,fun x => ?_,?_⟩
  · rw [abs_abs]; exact form_bound G S x
  intro i x t
  dsimp only
  by_cases hi : i ∈ S
  · rw [form_period G hi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [form_update G hi,form_update G hi]

theorem signed_circle (he : EvenDegrees G) : CircleFun (form G univ) := by
  refine ⟨(form_continuous G univ).measurable,form_bound G univ,?_⟩
  intro i x t
  have hh : (univ.erase i).filter (G.Adj i) = nbr G i := by
    ext j
    simp only [mem_filter,mem_erase,mem_univ,and_true,mem_nbr]
    exact and_iff_right_of_imp (fun h => h.ne.symm)
  rw [form_period G (mem_univ i),hh,show (nbr G i).card = deg G i from rfl,
    (he i).neg_one_pow,one_mul]

def I (G : SimpleGraph V) (S : Finset V) := ∫ x, |form G S x| ∂box V
def signed (G : SimpleGraph V) := ∫ x, form G univ x ∂box V

theorem I_pin (G : SimpleGraph V) (S : Finset V) (i : V) :
    I G S = ∫ x, |form G S (Function.update x i 0)| ∂box V :=
  pin_integral (absolute_circle G S) i (fun _ _ => congrArg abs (form_translate G (fun _ _ => rfl)))

theorem signed_pin (he : EvenDegrees G) (i : V) :
    signed G = ∫ x, form G univ (Function.update x i 0) ∂box V :=
  pin_integral (signed_circle he) i (fun _ _ => form_translate G (fun _ _ => rfl))

theorem signed_formula (he : EvenDegrees G) :
    signed G = (∏ i, Angle.H (deg G i)) * F G univ := by
  unfold signed
  simp_rw [form_kernel]
  exact fourier he

end Schrijver.Circular
