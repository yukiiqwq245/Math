import Schrijver.PointTriangle

/-! # The triangle estimate with an arbitrary common neighbor set -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def rate (G : SimpleGraph V) (m : ℕ) (i j k : V) :=
  corner G i j k * gapCost m (G.Adj i j)

def tripleRate (G : SimpleGraph V) (m : ℕ) (i j k : V) :=
  (1/2:ℝ)^m * Angle.H m ^ 2 * (rate G m i j k + rate G m j k i + rate G m k i j)

theorem Inn (G : SimpleGraph V) (S : Finset V) : 0 ≤ I G S :=
  integral_nonneg fun _ => abs_nonneg _

theorem Ione (G : SimpleGraph V) (S : Finset V) : I G S ≤ 1 := by
  have hh := integral_mono (absolute_circle G S).int
    (integrable_const (1:ℝ)) (form_bound G S)
  unfold I
  simpa only [integral_const,probReal_univ,one_smul] using hh

theorem single_int (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) :
    Integrable (singleCost G S m i j k l) (box V) := by
  have ht := (weight3_int G S m (G.Adj i j) i j k l).const_mul
    ((1/2:ℝ)^m * corner G i j k)
  exact ht.congr (Filter.Eventually.of_forall fun x => (single_identity _ _ _ _ _ _ _ x).symm)

theorem combined_int (G : SimpleGraph V) (S : Finset V) (m : ℕ) (i j k l : V) :
    Integrable (combined G S m i j k l) (box V) :=
  ((single_int G S m i j k l).add (single_int G S m j k i l)).add (single_int G S m k i j l)

theorem single_bound (G : SimpleGraph V) (h : TripleAway S i j k) (hl : l ∈ S)
    (hm : 0 < m) :
    (∫ x, singleCost G S m i j k l x ∂box V) ≤
      I G S * ((1/2:ℝ)^m * Angle.H m ^ 2 * rate G m i j k) := by
  simp_rw [single_identity]
  rw [integral_const_mul,weight3_average _ _ _ h hl]
  have hh := corner_pos G i j k
  have hp := Inn G S
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (gapWeight_mean hm (G.Adj i j)) (sq_nonneg _)) hp) (by positivity)) ?_
  unfold rate
  exact le_of_eq (by ring)

theorem combined_bound (G : SimpleGraph V) (h : TripleAway S i j k) (hl : l ∈ S)
    (hm : 0 < m) :
    (∫ x, combined G S m i j k l x ∂box V) ≤ I G S * tripleRate G m i j k := by
  have hi := single_int G S m i j k l
  have hj := single_int G S m j k i l
  have hk := single_int G S m k i j l
  unfold combined
  erw [integral_add (hi.add hj) hk]
  simp only [Pi.add_apply]
  rw [integral_add hi hj,tripleRate]
  refine (add_le_add (add_le_add (single_bound G h hl hm)
    (single_bound G h.last hl hm)) (single_bound G h.last.last hl hm)).trans_eq ?_
  ring

theorem triangle_bound (h : TripleAway S i j k) (ht : T ⊆ S) (hp : 0 < T.card)
    (hc : ∀ l ∈ T, Common G i j k l) :
    part G (insert i (insert j (insert k S))) i j k ≤ I G S * tripleRate G T.card i j k := by
  have ha := dark_circle G (insert i (insert j (insert k S))) h.ij h.ik h.jk
  have hb (l : V) (_ : l ∈ T) := combined_int G S T.card i j k l
  have hh := integral_mono (ha.int.const_mul (T.card:ℝ))
    (integrable_finsetSum T hb) (point_triangle h ht hc)
  rw [integral_const_mul,integral_finsetSum _ hb] at hh
  have hu := sum_le_sum (s:=T) (fun l hl => combined_bound G h (ht hl) hp)
  rw [sum_const,nsmul_eq_mul] at hu
  exact le_of_mul_le_mul_left (hh.trans hu) (Nat.cast_pos.mpr hp)

end Schrijver.Circular
