import Schrijver.GroundResidual

/-! # A diagonal charge for filling one gap -/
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


omit [Fintype V] in
theorem lost_shift (G : SimpleGraph V) (S : Finset V) (i j : V) (x : V → ℝ) (u : ℝ) :
    (∑ k ∈ lost G S i, Function.update x j (x j+u) k) =
      (∑ k ∈ lost G S i, x k) + if j ∈ lost G S i then u else 0 := by
  simpa only [add_sub_cancel_left] using
    sum_shift (fun t => t) x j (x j+u) (lost G S i)

def edgePart (n e : ℕ) (l : ℝ) :=
  1/((n:ℝ)-e) + (1 + e/l) / ((n:ℝ)-e)^2

def edgeRadius (G : SimpleGraph V) (S : Finset V) (i j : V) (l : ℝ) :=
  edgePart S.card (gaps G S i) l + edgePart S.card (gaps G S j) l

omit [Fintype V] in
theorem edgePart_pos (hl : 0 < l) (G : SimpleGraph V) (hi : i ∈ S) :
    0 < edgePart S.card (gaps G S i) l := by
  have hh := diagAt_pos G hi
  unfold diagAt at hh
  unfold edgePart
  positivity

theorem affine_charge (h : Confined G S W) (hl : 0 < l) (hs : l ≤ S.card - (W.card:ℝ))
    (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i) (ha : ¬G.Adj i j) (x : V → ℝ) :
    2*(x i-x j) ≤ grounded G S x + edgeRadius G S i j l := by
  let u := 1 / diagAt G S i
  let w := 1 / diagAt G S j
  let z := Function.update x i (x i + -u)
  let y := Function.update z j (z j + w)
  have hu : 0 < u := one_div_pos.mpr (diagAt_pos G hi)
  have hw : 0 < w := one_div_pos.mpr (diagAt_pos G hj)
  have hu' : diagAt G S i * u = 1 := mul_one_div_cancel (diagAt_pos G hi).ne'
  have hw' : diagAt G S j * w = 1 := mul_one_div_cancel (diagAt_pos G hj).ne'
  have hz : grounded G S z = grounded G S x - 2*x i + u - 2*u*(∑ k ∈ lost G S i, x k) := by
    unfold z
    rw [grounded_shift G hi]
    linarith only [congrArg (fun t => t*x i) hu',congrArg (fun t => t*u) hu']
  have hy : grounded G S y = grounded G S z + 2*x j + w + 2*w*(∑ k ∈ lost G S j, z k) := by
    unfold y
    rw [grounded_shift G hj,show z j = x j from Function.update_of_ne hji _ _]
    linarith only [congrArg (fun t => t*x j) hw',congrArg (fun t => t*w) hw']
  have hb : u+w+2*u*w + (gaps G S i * u^2 + gaps G S j * w^2)/l ≤ edgeRadius G S i j l := by
    have he : edgeRadius G S i j l =
        u+w+u^2+w^2+(gaps G S i * u^2 + gaps G S j * w^2)/l := by
      unfold edgeRadius edgePart u w diagAt
      simp only [div_pow]
      ring
    rw [he]; linarith only [sq_nonneg (u-w)]
  have he := ground_residual h hl hs i j hu.le hw.le y
  have ei : (∑ k ∈ lost G S i, y k) = (∑ k ∈ lost G S i, x k) + w := by
    unfold y z
    rw [lost_shift,if_pos (lost_mem.mpr ⟨hj,hji.symm,ha⟩),
      lost_shift,if_neg (lost_self _ _ _),add_zero]
  have ej : (∑ k ∈ lost G S j, y k) = (∑ k ∈ lost G S j, z k) := by
    unfold y
    rw [lost_shift,if_neg (lost_self _ _ _),add_zero]
  rw [ei,ej,hy,hz] at he
  linarith only [hb,he]

end Schrijver.Circular
