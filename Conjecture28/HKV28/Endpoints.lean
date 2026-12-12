import HKV28.Improve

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

/-- Compatibility between a coloring of the sheets and the wiring. -/
def Fit (π : Wiring E S) (a : S → A) :=
  ∀ e s, G.y e (a (π e s)) = G.x e (a s)
def pay (a : S → A) := ∏ s, G.contribution (a s)

omit [Fintype A] [DecidableEq E] [DecidableEq S] in
theorem pay_pos (a : S → A) : 0 < G.pay a := prod_pos fun _ _ => G.contribution_pos _

omit [Fintype E] [Fintype A] [Fintype S] [DecidableEq E] [DecidableEq S] in
lemma port_one (p : Port E S) (a : S → A) :
    G.portW π (1:ℝ) p a =
      if G.y p.1 (a (π p.1 p.2)) = G.x p.1 (a p.2)
      then 1 / bin (G.q p.1) (G.x p.1 (a p.2)) else 0 := by
  rw [portW,kernel_one (G.out_le p a)]
  have hb := G.by' p.1 (a (π p.1 p.2))
  simp only [inc,width,out]
  congr 1
  exact propext (by omega)

lemma port_nn (p : Port E S) (a : S → A) : 0 ≤ G.portW π (1:ℝ) p a := by
  rw [port_one]
  split
  · exact (one_div_pos.mpr (bin_pos (G.bx _ _))).le
  · exact le_rfl

lemma summand_one (a : S → A) :
    G.base a * ∏ p, G.portW π (1:ℝ) p a = if G.Fit π a then G.pay a else 0 := by
  split
  · next h =>
    rw [Fintype.prod_prod_type]
    simp_rw [port_one,if_pos (h _ _)]
    rw [Finset.prod_comm]
    simp only [base,pay,contribution,prod_inv_distrib,div_eq_mul_inv,prod_mul_distrib,one_mul]
  · next h =>
    unfold Fit at h
    push Not at h
    obtain ⟨e,s,hne⟩ := h
    have hz : G.portW π (1:ℝ) (e,s) a = 0 := by rw [port_one,if_neg hne]
    rw [prod_eq_zero (mem_univ (e,s)) hz,mul_zero]

theorem hard_sum : G.Zt π 1 = ∑ a, if G.Fit π a then G.pay a else 0 := by
  rw [Zt,Z_real]
  exact Fintype.sum_congr _ _ (G.summand_one π)

theorem Zt_one : G.Zt (identityW E Unit) 1 = G.hard := by
  rw [hard_sum,hard]
  let f (a : A) := if G.compatible a then G.contribution a else 0
  have hh : (∑ a, if G.Fit (identityW E Unit) a then G.pay a else 0) = ∑ a, f a := by
    refine Fintype.sum_equiv (Equiv.funUnique Unit A) _ _ ?_
    intro a
    change _ = f (a ())
    have hh' : G.Fit (identityW E Unit) a ↔ G.compatible (a ()) := by
      constructor
      · intro ha e; exact (ha e ()).symm
      · rintro ha e ⟨⟩; exact (ha e).symm
    simp [f,hh',pay]
  rw [hh,← Fintype.sum_subtype_add_sum_subtype G.compatible f]
  have ht (a : {a // G.compatible a}) : f a.val = G.contribution a.val := if_pos a.property
  have hf (a : {a // ¬G.compatible a}) : f a.val = 0 := if_neg a.property
  simp_rw [ht,hf]
  simp

omit [Fintype E] [Fintype A] [Fintype S] [DecidableEq E] [DecidableEq S] in
lemma port_at_zero (p : Port E S) (a : S → A) : G.portW π (0:ℝ) p a = (1/2:ℝ)^G.width p :=
  kernel_zero (G.out_le p a) (G.inc_le π p a)

omit [Fintype A] [DecidableEq E] [DecidableEq S] in
lemma prod_width (x : ℝ) :
    (∏ p : Port E S, x^G.width p) = (x^G.totalQ)^(Fintype.card S) := by
  rw [Fintype.prod_prod_type,Finset.prod_comm]
  simp [width,← prod_pow_eq_pow_sum,totalQ]

lemma Zt_zero :
    G.Zt π 0 = ((∑ a, G.w a) * (1/2:ℝ)^G.totalQ)^(Fintype.card S) := by
  rw [Zt,Z_real]
  simp_rw [port_at_zero,prod_width]
  rw [← sum_mul,mul_pow]
  have he := Fintype.prod_sum (fun _ : S => G.w)
  simp only [prod_const,card_univ] at he
  rw [he]; rfl

theorem press_zero [Nonempty S] :
    G.press π 0 = Real.log ((∑ a, G.w a) * (1/2:ℝ)^G.totalQ) := by
  rw [press,Zt_zero,Real.log_pow,div_eq_iff (sheets_pos S).ne']
  exact mul_comm _ _

lemma Zt_lower {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    (((1+t)/2)^G.totalQ)^(Fintype.card S) * G.Zt π 1 ≤ G.Zt π t := by
  rw [← G.prod_width (S:=S),Zt,Zt,Z_real,Z_real,mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_left_comm,← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod ?_ ?_) (G.base_pos a).le
  · exact fun p _ => mul_nonneg (by positivity) (G.port_nn π p a)
  · exact fun _ _ => kernel_lower _ _ _ ht.le h1

def logSoft (t : ℝ) := (G.totalQ:ℝ) * Real.log ((1+t)/2)

theorem press_lower [Nonempty S] {t : ℝ} (ht : 0 < t) (h1 : t < 1)
    (hz : 0 < G.Zt π 1) : G.logSoft t + G.press π 1 ≤ G.press π t := by
  have h := Real.log_le_log (mul_pos (by positivity) hz) (G.Zt_lower π ht h1)
  rw [Real.log_mul (by positivity) hz.ne',Real.log_pow,Real.log_pow] at h
  unfold logSoft press
  have hn := sheets_pos S
  field_simp
  unfold sheets
  linarith only [h]

omit [DecidableEq E] in
lemma Zt_cts : Continuous (G.Zt π) := by
  have hc : Continuous (fun x : ℂ => G.Z π (fun _ => x)) := by
    exact continuous_iff_continuousAt.mpr fun x =>
      (G.Z_diff π (fun z _ => z) (x:=x) (fun _ => differentiableAt_id)).continuousAt
  have he : G.Zt π = fun x : ℝ => (G.Z π (fun _ => (x:ℂ))).re := by
    funext x
    exact congrArg Complex.re (G.Z_cast π (fun _ => x))
  rw [he]
  exact Complex.continuous_re.comp (hc.comp Complex.continuous_ofReal)

end Net
end HKV
