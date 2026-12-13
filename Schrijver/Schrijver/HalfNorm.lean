import Schrijver.LocalHalf

/-! # Squared local norms with the exact open-row factor -/
noncomputable section
namespace Schrijver.Closure
open Real Finset Port Network Cutset
open scoped Classical

variable {A : Type} {E K D X Y : Finset A} {p : A → A} {a : A} {b : ℕ}

def loose (p : A → A) (E : Finset A) := E.filter fun a => p a ∉ E

def val (p : A → A) (E : Finset A) (b : ℕ) (X : Finset A) : ℝ :=
  (admissible p E b X).card

theorem total_norm (p : A → A) (E : Finset A) (b : ℕ) :
    ∑ X ∈ (loose p E).powerset, val p E b X ≤ E.card.choose b := by
  let t (D : Finset A) := D ∩ loose p E
  have hh (X) (hx : X ∈ (loose p E).powerset) :
      admissible p E b X ⊆ (powersetCard b E).filter fun D => t D = X := by
    intro D hd
    obtain ⟨hs,_,ht⟩ := adm_mem.mp hd
    refine mem_filter.mpr ⟨mem_powersetCard.mpr hs,?_⟩
    ext a
    rw [show t D = D ∩ loose p E from rfl,mem_inter]
    constructor
    · rintro ⟨hd,he⟩
      obtain ⟨ha,hn⟩ := mem_filter.mp he
      exact (ht a ha hn).mp hd
    · intro h
      have he := mem_powerset.mp hx h
      obtain ⟨ha,hn⟩ := mem_filter.mp he
      exact ⟨(ht a ha hn).mpr h,he⟩
  unfold val
  rw [← Nat.cast_sum,Nat.cast_le]
  refine (sum_le_sum (fun X hx => card_le_card (hh X hx))).trans ?_
  rw [sum_card_fiberwise_eq_card_filter,← card_powersetCard]
  exact card_filter_le _ _

def rowRate (q b : ℕ) : ℝ := if 0 < b ∧ b < q then √(1/2) else 1

theorem rate_nn (q b : ℕ) : 0 ≤ rowRate q b := by unfold rowRate; split <;> positivity

variable [Fintype A]

theorem max_norm (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a) (b : ℕ) (X : Finset A) :
    val p E b X ≤ rowRate E.card b ^ 2 * E.card.choose b := by
  rw [val,rowRate]
  split
  · rename_i h
    rw [sq_sqrt (by norm_num)]
    have ht : 2 * ((admissible p E b X).card : ℝ) ≤ E.card.choose b :=
      by exact_mod_cast local_half hi hn h.1 h.2 X
    linarith
  · rw [one_pow,one_mul,Nat.cast_le,← card_powersetCard]
    exact card_le_card (fun _ hd => mem_powersetCard.mpr (adm_mem.mp hd).1)

theorem row_norm (hi : Function.Involutive p) (hn : ∀ a ∈ E, p a ≠ a) (b : ℕ) :
    √(∑ X ∈ (loose p E).powerset, val p E b X ^ 2) ≤
      rowRate E.card b * E.card.choose b := by
  apply sqrt_le_iff.mpr
  refine ⟨mul_nonneg (rate_nn _ _) (Nat.cast_nonneg _),?_⟩
  have hh (X) : val p E b X ^ 2 ≤ rowRate E.card b ^ 2 * E.card.choose b * val p E b X := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (max_norm hi hn b X) (Nat.cast_nonneg _)
  refine (sum_le_sum (fun X _ => hh X)).trans ?_
  rw [← mul_sum,mul_pow,mul_assoc,sq ((E.card.choose b:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (total_norm p E b)
    (Nat.cast_nonneg _)) (sq_nonneg _)

end Schrijver.Closure
