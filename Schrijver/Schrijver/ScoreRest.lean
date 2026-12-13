import Schrijver.ScoreBalance

/-! # The residual score requirements when the rows are independent -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}

def remaining (G : SimpleGraph V) (u v : V) (r : V → ℕ) (P : Duo V) (i : V) :=
  if others u v i then r i - debt (nbr G v) P i else 0

theorem active_left (h : others u v i) :
    remaining G u v r P i = r i - debt (nbr G v) P i := if_pos h

theorem remaining_count (hn : ¬ G.Adj u v) (h2 : ∀ i ∈ nbr G v, 2 ≤ r i) (P : Duo V) :
    weight G u v r P = count (cutPair G u v) (remaining G u v r P) := by
  have h3 (i : V) : debt (nbr G v) P i ≤ r i := by
    by_cases hi : i ∈ nbr G v
    · have := h2 i hi
      unfold debt
      split <;> split <;> omega
    · simp [debt,hi]
  have he : completes G u v r P = scored (cutPair G u v) (remaining G u v r P) := by
    ext Y
    rw [mem_completes,mem_scored]
    refine and_congr_right fun hy => ?_
    have hl : Link G u v P := fun hh => (hn hh).elim
    rw [and_iff_right hl]
    constructor
    · intro h i
      by_cases hi : others u v i
      · rw [active_left hi,← h i hi,Nat.add_sub_cancel]
      have hs : Y i = ∅ :=
        eq_empty_of_forall_notMem (fun j hj => hi (hy.adj hj).2.1)
      rw [remaining,if_neg hi,hs,card_empty]
    · intro h i hi
      rw [h i,active_left hi,Nat.sub_add_cancel (h3 _)]
  rw [weight,count,he]

omit [Fintype V] in
theorem send_still {z : V × V} {S : Finset V} (hi : others z.1 z.2 i) :
    debt S P i = debt S (send P z) i := by
  simp [debt,send,hi.1,hi.2]

omit [Fintype V] in
theorem send_scores {z : V × V} {S : Finset V} (hz : z ∈ source S P) (hp : P.1 ⊆ S) :
    debt S P z.1 = 0 ∧ debt S P z.2 = 2 ∧
      debt S (send P z) z.1 = 1 ∧ debt S (send P z) z.2 = 1 := by
  obtain ⟨⟨h1,h2⟩,h3,h4,h5⟩ := source_iff.mp hz
  have h6 : z.1 ≠ z.2 := fun e => h4 (e ▸ h1)
  simp [debt,send,h1,h2,h3,h4,h5,h6,hp h1]

end Schrijver.Transfer
