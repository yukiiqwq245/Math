import Schrijver.FullPair
import Schrijver.Components

/-! # A finite descent criterion, with strict gain on the initial graph -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

theorem full_univ (G : SimpleGraph V) (v : V) : Full G univ v := by
  rw [Full,size,near_univ]; rfl

theorem near_eq (hf : Full G S v) : near G S v = nbr G v :=
  eq_of_subset_of_card_le (near_sub G S v) (le_of_eq hf.symm)

theorem adj_near (hf : Full G S v) (h : G.Adj v i) : i ∈ near G S v := by
  rw [near_eq hf]
  exact mem_nbr.mpr h

def Descends (G : SimpleGraph V) (p : ℕ → ℝ) (S : Finset V) : Prop :=
  ∃ T : Finset V, T.card < S.card ∧ slack G p T ≤ slack G p S ∧
    (S = univ → slack G p T < slack G p S)

theorem descend (he : EvenDegrees G) (h : ∀ S : Finset V, S.Nonempty → Descends G p S) :
    ∀ S : Finset V, 0 ≤ slack G p S := by
  suffices hh : ∀ n, ∀ S : Finset V, S.card = n → 0 ≤ slack G p S from fun S => hh _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hs
    by_cases hn : S.Nonempty
    · obtain ⟨T,ht,h1,_⟩ := h S hn
      exact (ih T.card (ht.trans_eq hs) T rfl).trans h1
    · rw [not_nonempty_iff_eq_empty.mp hn, slack, budget, sum_empty, F_empty he,log_one,sub_zero]

theorem strict_descent (he : EvenDegrees G) (hc : ¬CliqueComponents G)
    (h : ∀ S : Finset V, S.Nonempty → Descends G p S) :
    0 < slack G p univ := by
  have hn : (univ : Finset V).Nonempty := by
    by_contra hn
    exact hc (fun i => (hn ⟨i,mem_univ i⟩).elim)
  obtain ⟨T,_,_,hs⟩ := h univ hn
  exact lt_of_le_of_lt (descend he h T) (hs rfl)

theorem descent_one (hv : v ∈ S) (h : 0 < gain G p S v) : Descends G p S :=
  ⟨S.erase v, card_erase_lt_of_mem hv, (sub_pos.mp h).le, fun _ => sub_pos.mp h⟩

theorem descent_two (hu : u ∈ S) (h : 0 < gain G p S u + gain G p (S.erase u) v) :
    Descends G p S := by
  have hh : slack G p ((S.erase u).erase v) < slack G p S := by
    unfold gain at h
    linarith
  exact ⟨_,lt_of_le_of_lt (card_le_card (erase_subset _ _)) (card_erase_lt_of_mem hu),
    hh.le, fun _ => hh⟩

theorem descent_open (he : EvenDegrees G) (hp : Above G p) (hv : v ∈ S)
    (ho : ¬Full G S v) (hd : ∀ i ∈ S, size G S i ≤ size G S v) : Descends G p S := by
  have h := (open_gain he hp hv ho (fun i hi => hd i (mem_near.mp hi).2.1)).1
  refine ⟨S.erase v,card_erase_lt_of_mem hv,sub_nonneg.mp h,?_⟩
  exact fun heq => (ho (heq.symm ▸ full_univ G v)).elim

end Schrijver.Loop
