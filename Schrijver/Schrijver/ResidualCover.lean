import Schrijver.AbsoluteBase
import Schrijver.CoverIntegral
import Schrijver.SupportScale

/-! # A nonrecursive absolute bound after removing six vertices -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


open Marginal
variable {k o : V} {a b t r : ℝ}


variable {W : Finset V} {l u w : ℝ} {H : SimpleGraph V}

variable {N D E L : ℝ} {e : ℕ}

variable {g : ℕ}

variable {b : ℕ} {p : V × V} {A q : ℝ}


theorem Sparse.cover_I (h : Sparse G S W g) (hg : 6 ≤ g)
    (h1 : 2*g+3 ≤ S.card) (h2 : 3*g ≤ S.card+5) :
    I G S ≤ scale S.card * 2^g := by
  let a := S.card-g
  have he : a+g = S.card := by unfold a; omega
  obtain ⟨T,ht,hh⟩ := h.universal_set he
  have hm : 9 ≤ T.card := by omega
  refine (cover_integral h.confined ht (by omega) (g:=g) (by omega)).trans ?_
  have hs := cover_scale (m:=T.card) hg (by omega) (by omega)
  rw [← Nat.cast_add,show T.card+g = S.card by omega] at hs
  exact (mul_le_mul_of_nonneg_left (clique_base hm) (pow_nonneg (Angle.H_pos _).le _)).trans hs

omit [Fintype V] in
theorem Sparse.exists_outer (h : Sparse G S W g) (hs : g < S.card) :
    ∃ o ∈ S, o ∉ W := by
  by_contra! hx
  have ht := (card_le_card (show S ⊆ W from fun _ => hx _)).trans h.small
  omega
def missWeight (G : SimpleGraph V) (i j : V) : ℝ := if Gᶜ.Adj i j then 1 else 0

omit [Fintype V] in
theorem miss_eq (hn : i ≠ j) : missWeight G i j = if G.Adj i j then 0 else 1 := by
  by_cases h : G.Adj i j <;> simp [missWeight,SimpleGraph.compl_adj,hn,h]

omit [Fintype V] in
theorem sum_gaps (G : SimpleGraph V) (S : Finset V) (i : V) :
    (gaps G S i:ℝ) = ∑ j ∈ S, missWeight G i j := by
  rw [gaps,← mul_one ((lost G S i).card:ℝ),← nsmul_eq_mul,← sum_const,lost,sum_filter]
  exact sum_congr rfl fun j _ => by unfold missWeight; split <;> rfl

theorem count_miss (G : SimpleGraph V) (S : Finset V) :
    2 * (∑ e ∈ web S, missWeight G e.1 e.2) = ∑ i ∈ S, (gaps G S i:ℝ) := by
  let F := fun i j => if high (i,j) then missWeight G i j else 0
  have hh (i j : V) : F i j + F j i = missWeight G i j := by
    by_cases hn : i = j
    · subst j; simp [F,high,missWeight]
    have he : Fintype.equivFin V i ≠ Fintype.equivFin V j :=
      fun h => hn ((Fintype.equivFin V).injective h)
    rcases lt_or_gt_of_ne he with h|h
    · simp [F,high,h,h.not_gt]
    · have heq : missWeight G j i = missWeight G i j := by
        rw [miss_eq (Ne.symm hn),miss_eq hn,G.adj_comm]
      simp [F,high,h,h.not_gt,heq]
  rw [two_mul,web,sum_filter,sum_product]
  change (∑ i ∈ S, ∑ j ∈ S, F i j) + (∑ i ∈ S, ∑ j ∈ S, F i j) = _
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,sum_gaps]
  exact sum_congr rfl fun j _ => hh i j

theorem Sparse.missing_pairs (h : Sparse G S W g) (o : V) :
    (∑ p ∈ web (S.erase o), missWeight G p.1 p.2) ≤ (g:ℝ) := by
  have hh : (∑ i ∈ S.erase o, (gaps G (S.erase o) i:ℝ)) ≤ 2*g := by
    exact_mod_cast (h.smaller (erase_subset o S)).total
  linarith only [hh,count_miss G (S.erase o)]

theorem web_mono (hs : T ⊆ S) : web T ⊆ web S :=
  filter_subset_filter _ (product_subset_product hs hs)

end Schrijver.Circular
