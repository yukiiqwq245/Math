import Schrijver.RefreshThree
import Schrijver.BeamPair

/-! # Factoring a triangle integral over the three internal coordinates -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def ray (m : ℕ) (p : Prop) (i j k l : V) (x : V → ℝ) :=
  twinBeam m p (x l) (x i) (x j) * beam m (x k - x l)

def weight3 (G : SimpleGraph V) (S : Finset V) (m : ℕ) (p : Prop)
    (i j k l : V) (x : V → ℝ) := |form G S x| * ray m p i j k l x

omit [Fintype V] in
theorem ray_nn (m : ℕ) (p : Prop) (i j k l : V) (x : V → ℝ) :
    0 ≤ ray m p i j k l x := mul_nonneg (twin_nn _ _ _ _ _) (beam_nn _ _)

omit [Fintype V] in
theorem ray_le (m : ℕ) (p : Prop) (i j k l : V) (x : V → ℝ) :
    ray m p i j k l x ≤ 1 :=
  mul_le_one₀ (twin_le _ _ _ _ _) (beam_nn _ _) (beam_le _ _)

theorem weight3_cont (G : SimpleGraph V) (S : Finset V) (m : ℕ) (p : Prop)
    (i j k l : V) : Continuous (weight3 G S m p i j k l) := by
  unfold weight3 ray twinBeam
  refine (form_continuous _ _).abs.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_)
  · unfold beam; fun_prop
  · exact (gapWeight_cont m p).comp (by fun_prop)
  · unfold beam; fun_prop

theorem weight3_int (G : SimpleGraph V) (S : Finset V) (m : ℕ) (p : Prop)
    (i j k l : V) : Integrable (weight3 G S m p i j k l) (box V) := by
  apply bounded_integral (c:=1) (weight3_cont _ _ _ _ _ _ _ _).measurable
  intro x _
  rw [weight3,abs_mul,abs_abs,abs_of_nonneg (ray_nn _ _ _ _ _ _ _)]
  exact mul_le_one₀ (form_bound _ _ _) (ray_nn _ _ _ _ _ _ _) (ray_le _ _ _ _ _ _ _)

structure TripleAway (S : Finset V) (i j k : V) : Prop where
  fi : i ∉ S
  fj : j ∉ S
  fk : k ∉ S
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

omit [Fintype V] in
theorem TripleAway.last (h : TripleAway S i j k) : TripleAway S j k i :=
  ⟨h.fj,h.fk,h.fi,h.jk,h.ij.symm,h.ik.symm⟩

theorem weight3_replace (G : SimpleGraph V) (m : ℕ) (p : Prop)
    (h : TripleAway S i j k) (hl : l ∈ S) (x : V → ℝ) (u v z : ℝ) :
    weight3 G S m p i j k l (replaceThree i j k x u v z) =
      |form G S x| * (twinBeam m p (x l) u v * beam m (z-x l)) := by
  have hi := ne_of_mem_of_not_mem hl h.fi
  have hj := ne_of_mem_of_not_mem hl h.fj
  have hk := ne_of_mem_of_not_mem hl h.fk
  rw [weight3,ray,replaceThree,form_update G h.fi,form_update G h.fj,form_update G h.fk]
  simp [hi,hj,hk,h.ij.symm,h.ik.symm,h.jk.symm]

theorem weight3_average (G : SimpleGraph V) (m : ℕ) (p : Prop)
    (h : TripleAway S i j k) (hl : l ∈ S) :
    (∫ x, weight3 G S m p i j k l x ∂box V) =
      I G S * (Angle.H m ^ 2 * ∫ t, gapWeight m p t ∂uniform) := by
  rw [triple_refresh i j k (weight3_cont _ _ _ _ _ _ _ _).measurable
    (weight3_int G S m p i j k l),I,← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp_rw [weight3_replace G m p h hl,integral_const_mul,integral_mul_const,
    twin_integral]
  unfold beam
  rw [integral_const_mul,beam_shift]
  ring

end Schrijver.Circular
