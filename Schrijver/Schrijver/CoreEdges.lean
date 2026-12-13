import Schrijver.Core

/-! # Counting flags and internal directions -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

theorem bits_total (X : Row V) : (bits X).card = ∑ i, (X i).card := by
  have h := sum_fiberwise_of_maps_to (s:=bits X) (t:=univ) (g:=Prod.fst)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,row_count,rows_bits] at h
  exact h.symm

theorem induced_flags (G : SimpleGraph V) (S : Finset V) :
    flags (inducedOn G S) = inside G S := by
  ext ⟨i,j⟩
  rw [mem_flags,mem_inside,mem_near,on_adj]

theorem flags_eq (G : SimpleGraph V) : flags G = bits (nbr G) := by
  ext ⟨i,j⟩; simp

theorem degree_sum (G : SimpleGraph V) : (flags G).card = ∑ i, deg G i := by
  rw [flags_eq,bits_total]; rfl

theorem total_directed (hx : Directs G X) :
    2*(∑ i, (X i).card) = (flags G).card := by
  have hp : Port.Across (flags G) (bits X) (reverse G) := by
    refine ⟨by_reverse _,?_⟩
    rintro ⟨i,j⟩ h
    have he := mem_flags.mp h
    simp only [reverse,if_pos he,Prod.swap_prod_mk,mem_bits,hx.reverse he.symm]
  rw [← bits_total]
  exact hp.balance (subset_flags hx.sub)

theorem total_on (hx : Directs (inducedOn G S) X) :
    (∑ i, (X i).card) = edges G S := by
  rw [edges,← induced_flags,← total_directed hx,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem twice_edges (G : SimpleGraph V) (S : Finset V) :
    2 * edges G S = (inside G S).card := by
  have hp : Even (inside G S).card :=
    Port.stable_even (by_swap G S) le_rfl (by_swap G S).stable
  rw [edges,Nat.mul_div_cancel' (even_iff_two_dvd.mp hp)]

theorem sum_complete (U : Finset V) :
    (flags (completeOn U)).card = U.card * (U.card-1) := by
  rw [degree_sum,← sum_subset (subset_univ U) (fun i _ hi => complete_off hi),
    sum_congr rfl (fun _ hi => complete_deg hi),sum_const,nsmul_eq_mul,Nat.cast_id]

theorem induced_row (h : Loop.State G S X) :
    Directs (inducedOn G S) (project (inducedOn G S) X) := by
  apply of_flip (fun _ _ h => (mem_project.mp h).2)
  intro i j e
  rw [mem_project,mem_project,and_iff_left e,and_iff_left e.symm]
  exact h.flip i j (mem_near.mpr e)

theorem complete_row (h : Loop.State (completeOn (B ∪ W)) W X) :
    Directs (completeOn W) (project (completeOn W) X) := by
  have he : inducedOn (completeOn (B ∪ W)) W = completeOn W := by
    ext i j
    simp only [on_adj,complete_adj,mem_union]
    tauto
  have hh := induced_row h
  rwa [he] at hh

end Schrijver.Transfer
