import Schrijver.SchrijverArcs

/-!
# A statement audit for Schrijver's Conjecture B

Place this file in the extracted project directory. After `lake build Schrijver`,
run `lake env lean Schrijver_Statement_Audit.lean`.

The definitions and the two public theorem statements below use only mathlib
objects. The first theorem uses the printed real powers. The second is an
equivalent integer inequality, obtained by raising both sides to n factorial.
Both conclusions include the full equality criterion.
-/

noncomputable section
namespace StatementAudit
open Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count arc sets on the original labelled vertices. Each edge has exactly one
direction, a nonedge has none, and the two numbers at each vertex agree. -/
def count : ℕ :=
  (univ.filter fun T : Finset (V × V) =>
    (∀ i j, (if (i,j) ∈ T then 1 else 0) + (if (j,i) ∈ T then 1 else 0) =
      (if G.Adj i j then (1 : ℕ) else 0)) ∧
    (∀ i, (T.filter (fun e => e.1 = i)).card = (T.filter (fun e => e.2 = i)).card)).card

private theorem asArcs : count G = Schrijver.arcCount G := by
  unfold count Schrijver.arcCount
  congr 1
  ext T
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨h,hb⟩
    refine ⟨?_,?_,hb⟩
    · intro i j hij
      by_contra ha
      have hp := h i j
      simp [hij,ha] at hp
    · intro i j ha
      have hp := h i j
      by_cases hij : (i,j) ∈ T <;> by_cases hji : (j,i) ∈ T <;>
        simp [ha,hij,hji] at hp ⊢
  · intro h
    refine ⟨?_,h.balance⟩
    intro i j
    by_cases ha : G.Adj i j
    · have hp := h.choice i j ha
      by_cases hji : (j,i) ∈ T <;> simp [ha,hp,hji]
    · have h1 : (i,j) ∉ T := fun ht => ha (h.support i j ht)
      have h2 : (j,i) ∉ T := fun ht => ha (h.support j i ht).symm
      simp [ha,h1,h2]

/-- The claimed bound with the exact powers and complete graphs. -/
theorem real_statement (he : ∀ i, Even (G.degree i)) :
    (count G : ℝ) ≤ ∏ i, (count (⊤ : SimpleGraph (Fin (G.degree i + 1))) : ℝ) ^
        (((G.degree i : ℝ) + 1)⁻¹) ∧
    ((count G : ℝ) = ∏ i, (count (⊤ : SimpleGraph (Fin (G.degree i + 1))) : ℝ) ^
        (((G.degree i : ℝ) + 1)⁻¹) ↔
      ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j) := by
  simp only [asArcs]
  exact Schrijver.schrijver_arcs he

private theorem take_power (x k m : ℕ) (h : k+1 ∣ m) :
    ((x : ℝ) ^ (((k : ℝ) + 1)⁻¹)) ^ m = (x : ℝ) ^ (m / (k+1)) := by
  have hi : ((k : ℝ) + 1) * ((m / (k+1) : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' h
  have he : ((k : ℝ) + 1)⁻¹ * (m : ℝ) = ((m / (k+1) : ℕ) : ℝ) := by
    rw [← hi,inv_mul_cancel_left₀ (by positivity : (k : ℝ) + 1 ≠ 0)]
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (x : ℝ)),he,Real.rpow_natCast]

/-- An entirely integer statement. The denominators divide n factorial because
the degree of each vertex is strictly less than the number of vertices. -/
theorem integer_statement (he : ∀ i, Even (G.degree i)) :
    count G ^ (Fintype.card V).factorial ≤
      ∏ i, count (⊤ : SimpleGraph (Fin (G.degree i + 1))) ^
        ((Fintype.card V).factorial / (G.degree i + 1)) ∧
    (count G ^ (Fintype.card V).factorial =
      ∏ i, count (⊤ : SimpleGraph (Fin (G.degree i + 1))) ^
        ((Fintype.card V).factorial / (G.degree i + 1)) ↔
      ∀ i j, G.Reachable i j → i ≠ j → G.Adj i j) := by
  let m := (Fintype.card V).factorial
  let f (i : V) := count (⊤ : SimpleGraph (Fin (G.degree i + 1)))
  let R := ∏ i, (f i : ℝ) ^ (((G.degree i : ℝ) + 1)⁻¹)
  have hR : 0 ≤ R := prod_nonneg (fun _ _ => by positivity)
  have hm : m ≠ 0 := (Nat.factorial_pos _).ne'
  have hd (i : V) : G.degree i + 1 ∣ m :=
    Nat.dvd_factorial (Nat.succ_pos _) (G.degree_lt_card_verts i)
  have hr : R ^ m = ((∏ i, f i ^ (m / (G.degree i + 1)) : ℕ) : ℝ) := by
    unfold R
    rw [← prod_pow, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_pow]
    exact take_power _ _ _ (hd i)
  have hG : 0 ≤ (count G : ℝ) := Nat.cast_nonneg _
  obtain ⟨hl,heq⟩ := real_statement G he
  have bound := (pow_le_pow_iff_left₀ hG hR hm).2 hl
  have equality := (pow_left_inj₀ hG hR hm).trans heq
  rw [hr, ← Nat.cast_pow, Nat.cast_le] at bound
  rw [hr, ← Nat.cast_pow, Nat.cast_inj] at equality
  exact ⟨bound,equality⟩

#print axioms StatementAudit.real_statement
#print axioms StatementAudit.integer_statement

end StatementAudit
