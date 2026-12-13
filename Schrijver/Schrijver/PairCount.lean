import Schrijver.Toggle

/-! # Counting actual Eulerian orientations by local pairings -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : Sys V} {X : Row V}

theorem eq_cross (G : SimpleGraph V) (X : Row V) :
    (systems G).filter (fits G X) = Fintype.piFinset (fun i => cross (nbr G i) (X i)) := by
  ext m
  rw [mem_filter,mem_systems,Fintype.mem_piFinset]
  simp only [mem_cross]
  exact ⟨And.right,fun h => ⟨fun i => (h i).toPairs,h⟩⟩

def multiplicity (G : SimpleGraph V) := ∏ i, ((deg G i/2).factorial : ℝ)

theorem multiplicity_pos (G : SimpleGraph V) : 0 < multiplicity G :=
  prod_pos (fun _ _ => by exact_mod_cast Nat.factorial_pos _)

theorem cross_sum (hx : Directs G X) :
    ∑ m ∈ systems G, (if fits G X m then (1:ℝ) else 0) =
      if Balanced G X then multiplicity G else 0 := by
  rw [← sum_filter]
  by_cases hb : Balanced G X
  · rw [if_pos hb,eq_cross,sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
    exact prod_congr rfl fun i _ => by rw [cross_card (hx.sub i) (hb i)]; rfl
  · have h : (systems G).filter (fits G X) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hm => hb ((mem_filter.mp hm).2.balanced hx)
    rw [if_neg hb,h,sum_empty]

theorem eo_card (G : SimpleGraph V) :
    ((directed G).filter (Balanced G)).card = epsilon G := by
  rw [epsilon_card]
  have he : (directed G).filter (Balanced G) =
      univ.filter (fun X : Row V => Directs G X ∧ Balanced G X) := by
    ext; simp
  rw [he,Fintype.card_subtype]

theorem double_count (G : SimpleGraph V) :
    total G univ = (epsilon G:ℝ)*multiplicity G := by
  have h (m : Sys V) (hm : m ∈ systems G) :
      ways G univ m = ∑ X ∈ directed G, if fits G X m then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,ways,directions_eq hm]; rfl
  rw [total,sum_congr rfl h,sum_comm]
  have h1 (X : Row V) (hx : X ∈ directed G) := cross_sum (mem_directed.mp hx)
  rw [sum_congr rfl h1,← sum_filter,sum_const,nsmul_eq_mul,eo_card]

theorem eo_pos (he : EvenDegrees G) : 0 < epsilon G := by
  have h := total_pos he univ
  rw [double_count] at h
  exact_mod_cast pos_of_mul_pos_left h (multiplicity_pos G).le

end Schrijver.Loop
