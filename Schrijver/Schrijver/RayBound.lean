import Schrijver.OuterArc

/-! # The three possible extreme pairs in a triangle -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def Common (G : SimpleGraph V) (i j k l : V) :=
  G.Adj i l ∧ G.Adj j l ∧ G.Adj k l

omit [Fintype V] in
theorem Common.last (h : Common G i j k l) : Common G j k i l :=
  ⟨h.2.1,h.2.2,h.1⟩

omit [Fintype V] in
theorem outer_bound (h : Common G i j k l) (hh : tri x i j l ≤ 0) :
    outer3 G x i j k l ≤
      (1/2 * (|cos (x i+x j-2*x l)| * (1 - |cos (x i-x j)|))) * |cos (x k-x l)| := by
  rw [outer3,arc,if_pos h.1,arc,if_pos h.2.1,arc,if_pos h.2.2,abs_mul]
  exact mul_le_mul_of_nonneg_right (extreme_pair hh) (abs_nonneg _)

omit [Fintype V] in
theorem ray_bound (m : ℕ) (h : Common G i j k l) (ht : tri x i j k ≤ 0)
    (hh : tri x i j l ≤ 0) :
    inner3 G x i j k * outer3 G x i j k l ^ m ≤
      (1/2:ℝ)^m * corner G i j k * ray m (G.Adj i j) i j k l x := by
  have hn : 0 ≤ outer3 G x i j k l := abs_nonneg _
  have hp : 0 ≤ inner3 G x i j k := abs_nonneg _
  refine (mul_le_mul (inner_bound G ht) (pow_le_pow_left₀ hn (outer_bound h hh) m)
    (pow_nonneg hn _) (hp.trans (inner_bound G ht))).trans_eq ?_
  simp only [ray,twinBeam,beam,gapWeight,mul_pow]
  ring

omit [Fintype V] in
theorem inner_cycle (G : SimpleGraph V) (x : V → ℝ) (i j k : V) :
    inner3 G x i j k = inner3 G x j k i := by
  unfold inner3
  congr 1
  ring

omit [Fintype V] in
theorem outer_cycle (G : SimpleGraph V) (x : V → ℝ) (i j k l : V) :
    outer3 G x i j k l = outer3 G x j k i l := by
  unfold outer3
  congr 1
  ring

def limit3 (G : SimpleGraph V) (m : ℕ) (i j k l : V) (x : V → ℝ) :=
  (1/2:ℝ)^m * corner G i j k * ray m (G.Adj i j) i j k l x

omit [Fintype V] in
theorem limit3_nn (G : SimpleGraph V) (m : ℕ) (i j k l : V) (x : V → ℝ) :
    0 ≤ limit3 G m i j k l x :=
  mul_nonneg (mul_nonneg (by positivity) (corner_pos _ _ _ _).le) (ray_nn _ _ _ _ _ _ _)

omit [Fintype V] in
theorem three_limits (m : ℕ) (h : Common G i j k l) (ht : tri x i j k ≤ 0) :
    inner3 G x i j k * outer3 G x i j k l ^ m ≤
      limit3 G m i j k l x + limit3 G m j k i l x + limit3 G m k i j l x := by
  have hn := limit3_nn G m i j k l x
  have hn' := limit3_nn G m j k i l x
  have hn'' := limit3_nn G m k i j l x
  have h2 : tri x j k i ≤ 0 := (tri_last _ _ _ _).symm.trans_le ht
  have h3 : tri x k i j ≤ 0 := (tri_last _ _ _ _).symm.trans_le h2
  rcases extreme_exists l ht with ha | hb | hc
  · exact (ray_bound m h ht ha).trans
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right hn') hn'')
  · rw [inner_cycle,outer_cycle]
    exact (ray_bound m h.last h2 hb).trans
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left hn) hn'')
  · rw [inner_cycle,outer_cycle,inner_cycle G x j,outer_cycle G x j]
    exact (ray_bound m h.last.last h3 hc).trans (le_add_of_nonneg_left (add_nonneg hn hn'))

end Schrijver.Circular
