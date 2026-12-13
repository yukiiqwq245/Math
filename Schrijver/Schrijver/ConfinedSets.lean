import Schrijver.DegreeMargin

/-! # Missing edges of a residual graph and all of its restrictions -/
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


structure Sparse (G : SimpleGraph V) (S W : Finset V) (g : ℕ) : Prop where
  confined : Confined G S W
  small : W.card ≤ g
  total : (∑ i ∈ S, gaps G S i) ≤ 2*g
  single : ∀ i ∈ S, gaps G S i + 2 ≤ g

omit [Fintype V] in
theorem gaps_mono (hs : T ⊆ S) (G : SimpleGraph V) (i : V) : gaps G T i ≤ gaps G S i :=
  card_le_card (filter_subset_filter _ hs)

omit [Fintype V] in
theorem Sparse.smaller (h : Sparse G S W g) (hs : T ⊆ S) : Sparse G T W g := by
  refine ⟨h.confined.restrict hs,h.small,?_,fun i hi =>
    (Nat.add_le_add_right (gaps_mono hs G i) 2).trans (h.single i (hs hi))⟩
  exact (sum_le_sum (fun i _ => gaps_mono hs G i)).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans h.total)

def rare (G : SimpleGraph V) (d : ℕ) := univ.filter (fun i => deg G i < d)

theorem gaps_all (ho : Fintype.card V = d+1) (G : SimpleGraph V) (i : V) :
    gaps G univ i = d - deg G i := by
  have hh := Triangle.add_deg G i
  rw [deg_complete,ho] at hh
  have he : lost G univ i = nbr Gᶜ i := by
    ext j; simp [lost_mem,nbr,SimpleGraph.compl_adj]
  rw [gaps,he,← deg]
  omega

theorem rare_confined (ho : Fintype.card V = d+1) (G : SimpleGraph V) :
    Confined G univ (rare G d) := by
  intro i j _ hj hn ha
  have hp : 0 < gaps G univ i := card_pos.mpr ⟨j,lost_mem.mpr ⟨hj,hn,ha⟩⟩
  rw [gaps_all ho] at hp
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem narrow_sparse (he : EvenDegrees G) (hn : NarrowCase G d) :
    Sparse G univ (rare G d) (d/3) := by
  have ht : ∀ i, gaps G univ i = d-deg G i := gaps_all hn.order G
  have hp := hn.large
  obtain ⟨r,hr⟩ := hn.even
  have he' (i : V) : gaps G univ i = 2*(gaps G univ i/2) := by
    obtain ⟨z,hz⟩ := he i
    rw [ht]; omega
  have hh : (∑ i, gaps G univ i) = 2*(∑ i, gaps G univ i/2) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => he' _
  have hR : 3*(∑ i, gaps G univ i) ≤ 2*d := by simp_rw [ht]; exact hn.total
  have hb : (∑ i, gaps G univ i) ≤ 2*(d/3) := by omega
  refine ⟨rare_confined hn.order _,?_,hb,?_⟩
  · have h1 : 2*(rare G d).card ≤ ∑ i ∈ rare G d, gaps G univ i := by
      rw [mul_comm,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      have hl := (mem_filter.mp hi).2
      have := he' i
      rw [ht] at this ⊢
      omega
    have h2 := h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Nat.zero_le _))
    omega
  · intro i _
    have h1 := hn.individual i
    have := he' i
    rw [ht] at this ⊢
    omega

end Schrijver.Circular
