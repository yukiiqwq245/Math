import Schrijver.Replace
import Schrijver.Fibres

/-! # The deletion identity for the finite partition sum -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
  {T : Finset (V × V)} {m : Sys V}

def terminalSum (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) :=
  ∑ T ∈ feasible G S v m, factorT G S v T

theorem attach_count (he : EvenDegrees G) (ht : T ∈ terms G S v) :
    (systems G).card * ∑ Y ∈ codes G (S.erase v), weight G (attached Y T) =
    ∑ m ∈ systems G, ((completions G S v m T).card:ℝ) := by
  have h (Y : Row V) (hy : Y ∈ codes G (S.erase v)) :
      (systems G).card*weight G (attached Y T) =
        ∑ m ∈ systems G, if accepts (attached Y T) m then (1:ℝ) else 0 := by
    rw [← sum_filter,used_filter,sum_const,nsmul_eq_mul,mul_one,
      used_card he (attach_sub (mem_codes.mp hy) (mem_terms.mp ht).1)]
  rw [mul_sum,sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl

theorem suppress (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) :
    ∑ T ∈ terms G S v, factorT G S v T * ((completions G S v m T).card:ℝ) =
    ways G (S.erase v) m * terminalSum G S v m := by
  rw [terminalSum,mul_sum]
  calc
    _ = ∑ T ∈ feasible G S v m, factorT G S v T * ((completions G S v m T).card:ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro T ht hn
      have h0 : ¬(completions G S v m T).Nonempty :=
        fun h => hn (mem_feasible.mpr ⟨ht,h⟩)
      simp [not_nonempty_iff_eq_empty.mp h0]
    _ = _ := sum_congr rfl fun T ht => by rw [equal_fibres ht,mul_comm]

theorem deletion (he : EvenDegrees G) (S : Finset V) (v : V) :
    total G S = ∑ m ∈ systems G, ways G (S.erase v) m * terminalSum G S v m := by
  have h (Y : Row V) (hy : Y ∈ codes G (S.erase v)) := replace_star he (mem_codes.mp hy)
  rw [weights he,split_codes G S v,sum_congr rfl h,sum_comm,mul_sum]
  have hw (T : Finset (V × V)) (ht : T ∈ terms G S v) :
      (systems G).card * (∑ Y ∈ codes G (S.erase v), factorT G S v T*weight G (attached Y T)) =
      ∑ m ∈ systems G, factorT G S v T*((completions G S v m T).card:ℝ) := by
    rw [← mul_sum,mul_left_comm,attach_count he ht,← mul_sum]
  rw [sum_congr rfl hw,sum_comm]
  exact sum_congr rfl fun m _ => suppress G S v m

theorem term_card (ht : T ∈ terms G S v) : T.card ≤ deg G v := by
  obtain ⟨hu,hi⟩ := mem_terms.mp ht
  rw [← hi.card_eq]
  exact (card_le_card (groups_sub hu)).trans (size_le G S v)

end Schrijver.Loop
