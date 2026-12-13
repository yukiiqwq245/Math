import Schrijver.FillIntegral

/-! # Complementary energy and the cost of a confined set of missing edges -/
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


def lost (G : SimpleGraph V) (S : Finset V) (i : V) := S.filter (Gᶜ.Adj i)

def gaps (G : SimpleGraph V) (S : Finset V) (i : V) := (lost G S i).card

def diagAt (G : SimpleGraph V) (S : Finset V) (i : V) := (S.card:ℝ) - gaps G S i

def Confined (G : SimpleGraph V) (S W : Finset V) :=
  ∀ ⦃i j⦄, i ∈ S → j ∈ S → i ≠ j → ¬ G.Adj i j → i ∈ W

omit [Fintype V] in
theorem lost_mem : j ∈ lost G S i ↔ j ∈ S ∧ i ≠ j ∧ ¬ G.Adj i j := by
  simp [lost,SimpleGraph.compl_adj]

omit [Fintype V] in
theorem lost_self (G : SimpleGraph V) (S : Finset V) (i : V) : i ∉ lost G S i :=
  fun hi => (lost_mem.mp hi).2.1 rfl

omit [Fintype V] in
theorem lost_sub (G : SimpleGraph V) (S : Finset V) (i : V) : lost G S i ⊆ S :=
  filter_subset _ _

omit [Fintype V] in
theorem Confined.lost_subset (h : Confined G S W) (hi : i ∈ S) : lost G S i ⊆ W := by
  intro j hj
  obtain ⟨hj,hne,ha⟩ := lost_mem.mp hj
  exact h hj hi hne.symm (fun hj => ha hj.symm)

omit [Fintype V] in
theorem Confined.restrict (h : Confined G S W) (hs : T ⊆ S) : Confined G T W :=
  fun _ _ hi hj => h (hs hi) (hs hj)

omit [Fintype V] in
theorem Confined.increase (h : Confined G S W) (hle : G ≤ H) : Confined H S W :=
  fun _ _ hi hj hn ha => h hi hj hn (fun hx => ha (hle hx))

omit [Fintype V] in
theorem diagAt_pos (G : SimpleGraph V) (hi : i ∈ S) : 0 < diagAt G S i := by
  rw [diagAt,sub_pos,Nat.cast_lt]
  exact card_lt_card ⟨lost_sub G S i,fun h => lost_self G S i (h hi)⟩

def grounded (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :=
  energy G S x + (∑ i ∈ S, x i)^2

theorem complement_energy (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :
    grounded G S x = S.card * (∑ i ∈ S, x i^2) - energy Gᶜ S x := by
  have he : energy G S x + energy Gᶜ S x = ∑ e ∈ web S, (x e.1 - x e.2)^2 := by
    rw [energy,energy,linksOn,linksOn,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    by_cases h : G.Adj e.1 e.2 <;> simp [h,SimpleGraph.compl_adj,(mem_web he).2.2]
  rw [grounded,← variance_identity,← he]; ring

theorem links_web {e : V × V} (he : e ∈ linksOn G S) : e ∈ web S :=
  (mem_filter.mp he).1

theorem grounded_lower (h : Confined G S W) (hl : l ≤ S.card - (W.card:ℝ)) (x : V → ℝ) :
    l * (∑ i ∈ S, x i^2) ≤ grounded G S x := by
  have hs : linksOn Gᶜ S ⊆ web (S ∩ W) := by
    intro e he
    obtain ⟨hi,hj,hn,ha⟩ := links_mem he
    have hp := (SimpleGraph.compl_adj G _ _).mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨hi,h hi hj hn hp.2⟩,
      mem_inter.mpr ⟨hj,h hj hi hn.symm (fun h => hp.2 h.symm)⟩⟩,
      (mem_filter.mp (links_web he)).2⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun e : V × V => (x e.1-x e.2)^2)
    hs (fun _ _ _ => sq_nonneg _)
  have h2 : (S ∩ W).card * (∑ i ∈ S ∩ W, x i^2) ≤
      (W.card:ℝ) * (∑ i ∈ S, x i^2) :=
    mul_le_mul (Nat.cast_le.mpr (card_le_card inter_subset_right))
      (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _))
      (by positivity) (by positivity)
  rw [complement_energy,le_sub_iff_add_le]
  unfold energy
  linarith only [h1,h2,variance_identity (S ∩ W) x,sq_nonneg (∑ i ∈ S ∩ W, x i),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ ∑ i ∈ S, x i^2 by positivity)]

end Schrijver.Circular
