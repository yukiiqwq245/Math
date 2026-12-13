import Schrijver.OneChoice
import Schrijver.TerminalFn

/-! # An angular bound in the one-open-neighbour case -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v j : V}
  {m : Sys V} {x : ℝ}

open Patterns

theorem radial_identity (hx : x ∈ Set.Ioo 0 π) :
    sin x*√(1+slope x^2) = 1 := by
  have hp := sin_pos_of_mem_Ioo hx
  have h : (sin x*√(1+slope x^2))^2 = 1 := by
    rw [mul_pow,sq_sqrt (by positivity),slope,div_pow,sq_abs]
    field_simp
    linarith only [sin_sq_add_cos_sq x]
  have hl : 0 ≤ sin x*√(1+slope x^2) := by positivity
  nlinarith

theorem select_bound (he : EvenDegrees G) (hm : m ∈ systems G) (h : Single G S v j)
    (hx : x ∈ Set.Ioo 0 π) (a : V) :
    sin x^deg G v*mass (selected G S v j m a) (fun _ => slope x) ≤
      sin x^2 + if entire G S v j m a then 1-sin x^2 else 0 := by
  have hp := sin_pos_of_mem_Ioo hx
  let A := selectAll G S v j a
  let P := selected G S v j m a
  let k := (cover P).card
  have hs : cover P ⊆ A := cover_fit _ _
  have hi : Set.InjOn Prod.fst (↑(cover P) : Set (V × V)) :=
    fun _ hb _ hc => select_inj G S v j a (hs hb) (hs hc)
  have hh : A.card = deg G v := (select_card G S v j a).trans h.at_v
  have hk : k ≤ deg G v := (card_le_card hs).trans_eq hh
  have hv : Valid P Prod.fst := (valid hm S v).shrink A
  calc
    _ ≤ sin x^deg G v*√(1+slope x^2)^k :=
        mul_le_mul_of_nonneg_left (sparse_constant hv (slope_nn hx) hi) (by positivity)
    _ = sin x^(deg G v-k) := by
      calc
        _ = sin x^(deg G v-k)*(sin x*√(1+slope x^2))^k := by
          rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel hk]
        _ = _ := by rw [radial_identity hx,one_pow,mul_one]
    _ ≤ _ := by
      split
      · rw [add_sub_cancel]
        exact pow_le_one₀ hp.le (sin_le_one _)
      · next hn =>
        have hne : k ≠ deg G v := fun heq => hn (eq_of_subset_of_card_le hs (hh.trans heq.symm).le)
        obtain ⟨m1,h1⟩ := he v
        obtain ⟨m2,h2⟩ := hv.cover_even (Subset.rfl : P ⊆ P)
        have h2' : k = m2+m2 := h2
        rw [add_zero]
        exact pow_le_pow_of_le_one hp.le (sin_le_one _) (by omega)

theorem terminal_single (he : EvenDegrees G) (hm : m ∈ systems G) (h : Single G S v j)
    (hx : x ∈ Set.Ioo 0 π) : terminalFn G S v m x ≤ (1+sin x^2)/2 := by
  have hh : ((free G S v j).filter (entire G S v j m)).card ≤ 1 := by
    exact card_le_one.mpr fun a ha b hb => full_unique hm h (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h0 : 0 ≤ 1-sin x^2 := by linarith [sin_sq_add_cos_sq x,sq_nonneg (cos x)]
  have h1 := sum_le_sum (s:=free G S v j) (fun a _ => select_bound he hm h hx a)
  rw [← mul_sum,single_average h,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,
    sum_const,nsmul_eq_mul] at h1
  have h2 : (2:ℝ) ≤ q G S v j := by exact_mod_cast h.many
  have h3 : (((free G S v j).filter (entire G S v j m)).card:ℝ) ≤ 1 := by exact_mod_cast hh
  rw [terms_eq _ _ _ _ hx]
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < q G S v j)
  unfold q at *
  linarith only [h1,mul_le_mul_of_nonneg_right h3 h0,mul_le_mul_of_nonneg_right h2 h0]

end Schrijver.Loop
