import Schrijver.Single

/-! # At most one selection can cover all the available places -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v j : V}
  {T : Finset (V × V)} {m : Sys V}

open Patterns

theorem selected_count (h : Single G S v j) (ht : T ∈ terms G S v) :
    ((free G S v j).filter fun a => T ⊆ selectAll G S v j a).card =
    if j ∈ groups T then 1 else q G S v j := by
  by_cases hj : j ∈ groups T
  · obtain ⟨b,hb⟩ := mem_groups.mp hj
    rw [if_pos hj,card_eq_one]
    refine ⟨b,?_⟩
    ext a
    rw [mem_filter,h.selected ht a,mem_singleton]
    constructor
    · rintro ⟨_,he⟩
      exact (he _ hb).symm
    · rintro rfl
      have hi := row_size (mem_terms.mp ht).2 j
      exact ⟨rows_sub (mem_terms.mp ht).1 j hb,fun i hi' => card_le_one.mp hi _ hi' _ hb⟩
  · rw [if_neg hj]
    have he : rows T j = ∅ := not_nonempty_iff_eq_empty.mp (mt mem_groups.mpr hj)
    have hs (a : V) (_ : a ∈ free G S v j) : T ⊆ selectAll G S v j a :=
      (h.selected ht a).mpr (by simp [he])
    rw [filter_true_of_mem hs]; rfl

theorem select_average (h : Single G S v j) (ht : T ∈ terms G S v) (t : ℝ) :
    ∑ a ∈ free G S v j, (if T ⊆ selectAll G S v j a then t^T.card else 0) =
      (q G S v j:ℝ)*∏ x ∈ T, values G S v t x := by
  have hp : 0 < (q G S v j:ℝ) := by exact_mod_cast q_pos h.at_j
  rw [← sum_filter,sum_const,nsmul_eq_mul,selected_count h ht,h.weight ht t]
  split <;> push_cast <;> field_simp

def selected (G : SimpleGraph V) (S : Finset V) (v j : V) (m : Sys V) (a : V) :=
  fit (feasible G S v m) (selectAll G S v j a)

theorem single_average (h : Single G S v j) (m : Sys V) (t : ℝ) :
    ∑ a ∈ free G S v j, mass (selected G S v j m a) (fun _ => t) =
      (q G S v j:ℝ)*mass (feasible G S v m) (values G S v t) := by
  unfold selected fit mass
  simp_rw [sum_filter,prod_const]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun _ ht => select_average h (mem_feasible.mp ht).1 t

def entire (G : SimpleGraph V) (S : Finset V) (v j : V) (m : Sys V) (a : V) :=
  cover (selected G S v j m a) = selectAll G S v j a

theorem full_unique (hm : m ∈ systems G) (h : Single G S v j) {a b : V}
    (ha : entire G S v j m a) (hb : entire G S v j m b) : a = b := by
  by_contra hn
  have sub (c : V) : selected G S v j m c ⊆ feasible G S v m := fun _ h => (mem_fit.mp h).1
  have he := (valid hm S v).difference_even (sub a) (sub b)
  unfold entire at ha hb
  rw [ha,hb] at he
  have hh : Even (selectAll G S v j a \ selectAll G S v j b).card := by
    convert! he using 2
    ext p; simp only [mem_sdiff]
  rw [select_diff h.at_j hn,card_singleton] at hh
  exact (by decide : ¬Even 1) hh

end Schrijver.Loop
