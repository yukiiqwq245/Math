import Schrijver.SealBudget

/-! # Strict descent for every dense block that meets the exterior -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

open Scalar
variable {r : ℕ → ℝ}

theorem division (h : TwinSet G S B W d) (he : EvenDegrees G) :
    Division G (B ∪ W) (S \ (B ∪ W)) := by
  refine ⟨sdiff_disjoint.symm,?_⟩
  intro i hi j hj
  rw [union_sdiff_of_subset h.within]
  exact (mem_near.mp (adj_near (h.all_full he hi) (mem_nbr.mp hj))).2.1

theorem discount_bound (h : DenseBlock G S B W d) (he : EvenDegrees G)
    (hc : G.Preconnected) (hz : cutSize G B W ≠ 0) (R : Finset V) :
    saving G (B ∪ W) R * allowance G B W d <
      exp (fullValue G (B ∪ W) + (sealed G (B ∪ W) R).card * beta d) := by
  have heq : Exterior.multiplicity G B W =
      (sealed G (B ∪ W) R).card+(mixed G (B ∪ W) R).card := by
    unfold Exterior.multiplicity
    rw [← outer_groups h.toTwinSet]
    exact sealed_count _ _ _
  rw [saving,allowance,exp_add,exp_add,mul_left_comm]
  exact mul_lt_mul_of_pos_left ((Exterior.Block.params h he hc hz).strict_discount heq) (exp_pos _)

theorem exterior_move (h : DenseBlock G S B W d) (he : EvenDegrees G) (hp : Above G r)
    (hc : G.Preconnected) (hz : cutSize G B W ≠ 0) : Descends G r S := by
  let U := B ∪ W
  let R := S \ U
  have hd := division h.toTwinSet he
  have hs : B ∪ W ∪ R = S := union_sdiff_of_subset h.within
  have htop : ∀ i ∈ R, size G (B ∪ W ∪ R) i ≤ d := fun i hi => by
    rw [hs]
    exact h.top i (mem_sdiff.mp hi).1
  have h1 := exterior_average h hd he hc hz
  have h2 := (discount_bound h he hc hz R).trans_le
    (exp_le_exp.mpr (exterior_budget hd he hp (h.toBlock.even he) htop))
  have h3 := h1.trans_lt (mul_lt_mul_of_pos_left h2 (F_pos he _))
  rw [hs] at h3
  have hr : R.card < S.card := by
    obtain ⟨i,hi⟩ := h.members
    have hi' : i ∈ U := mem_union_left _ hi
    exact card_lt_card ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh (h.within hi'))).2 hi'⟩
  have hu : slack G r R < slack G r S := by
    have hh := log_lt_log (F_pos he S) h3
    rw [log_mul (F_pos he _).ne' (exp_pos _).ne',log_exp] at hh
    unfold slack
    change log (F G S) < log (F G R) + (budget G r S - budget G r R) at hh
    linarith
  exact ⟨R,hr,hu.le,fun _ => hu⟩

end Schrijver.Cutset
