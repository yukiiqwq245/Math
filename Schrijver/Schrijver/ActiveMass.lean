import Schrijver.ActiveToggle

/-! # Counting balanced assignments with free incident ends -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {m : Sys V} {i j : V} {d : ℕ}

def edges (G : SimpleGraph V) (S : Finset V) := (inside G S).card / 2

theorem flags_reciprocity (hm : m ∈ systems G) (S : Finset V) :
    (2:ℝ)^((flags G).card/2) * ways G S m =
      2^(edges G S) * (loose G S m).card := by
  have hh := reciprocity (by_local hm) (by_swap G S)
  rw [(by_local hm).class_size,(by_swap G S).class_size,dual_card,
    ← fixedBits,loose_card hm S] at hh
  push_cast at hh
  exact hh

theorem partial_cross (hx : Partial G S X) :
    ∑ m ∈ systems G, (if fits G X m then (1:ℝ) else 0) =
      if Balanced G X then multiplicity G else 0 := by
  rw [← sum_filter]
  by_cases hb : Balanced G X
  · rw [if_pos hb,eq_cross,sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
    exact prod_congr rfl fun i _ => by rw [cross_card (hx.sub i) (hb i)]; rfl
  · have h : (systems G).filter (fits G X) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hm => hb (fun i => ((mem_filter.mp hm).2 i).balance (hx.sub i))
    rw [if_neg hb,h,sum_empty]

theorem loose_sum (G : SimpleGraph V) (S : Finset V) :
    (∑ m ∈ systems G, ((loose G S m).card:ℝ)) =
      (admissible G S).card * multiplicity G := by
  have hh (m : Sys V) (_ : m ∈ systems G) :
      ((loose G S m).card:ℝ) =
        ∑ X ∈ localRows G S, if fits G X m then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [sum_congr rfl hh,sum_comm]
  have ht (X) (hx : X ∈ localRows G S) := partial_cross (mem_localRows.mp hx)
  rw [sum_congr rfl ht,← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem active_mass (G : SimpleGraph V) (S : Finset V) :
    (2:ℝ)^((flags G).card/2) * total G S =
      2^(edges G S) * (admissible G S).card * multiplicity G := by
  rw [total,mul_sum,sum_congr rfl (fun _ hm => flags_reciprocity hm S),
    ← mul_sum,loose_sum,mul_assoc]

theorem active_identity (he : EvenDegrees G) (S : Finset V) :
    2^(edges G S) * ((admissible G S).card:ℝ) =
      F G S * (2:ℝ)^((flags G).card/2) * ∏ i, scale (deg G i) := by
  apply mul_right_cancel₀ (multiplicity_pos G).ne'
  rw [← active_mass,F,system_scale he]
  have hp := multiplicity_pos G
  have hq : 0 < ∏ i, scale (deg G i) := prod_pos fun _ _ => scale_pos _
  field_simp

end Schrijver.Loop
