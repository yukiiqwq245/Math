import Schrijver.ResidualCover

/-! # Uniform bounds for a complete or incomplete anchored triangle -/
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


def unitCost (b : ℕ) := (1/2:ℝ)^b * (16/25)^2 / ((b:ℝ)^2*(b+1))

def unitExact (b : ℕ) := (1/2:ℝ)^b * Angle.H b^2 * (2/π * (1/((b:ℝ)*(b+1))))

def factorPair (G : SimpleGraph V) (b : ℕ) (i j : V) :=
  3/2 + ((b:ℝ)/2+1)*missWeight G i j

theorem exact_le_unit (hb : 0 < b) : unitExact b ≤ unitCost b := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hh := (H_square hb).trans (div_le_div_of_nonneg_right density hp.le)
  unfold unitExact unitCost
  calc
    _ ≤ (1/2:ℝ)^b * (16/25/b) * (16/25 * (1/((b:ℝ)*(b+1)))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity))
        (mul_le_mul_of_nonneg_right density (by positivity)) (by positivity) (by positivity)
    _ = _ := by field_simp

theorem unit_decay (hb : 0 < b) (hm : b+4 ≤ m) : unitCost m ≤ unitCost b / 16 := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hh : (b:ℝ) ≤ m := by exact_mod_cast (by omega : b ≤ m)
  have h1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm
  unfold unitCost
  calc
    _ ≤ (1/2:ℝ)^(b+4)*(16/25)^2/((b:ℝ)^2*(b+1)) := by gcongr
    _ = _ := by rw [pow_add]; ring

omit [Fintype V] in
theorem rate_formula (ho : G.Adj o i) (hj : G.Adj o j) (hn : i ≠ j) (hb : 0 < b) :
    tripleRate G b o i j = unitExact b * factorPair G b i j := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  rw [factorPair,miss_eq hn]
  by_cases he : G.Adj i j
  · simp only [tripleRate,rate,corner,ho,hj,ho.symm,hj.symm,he,he.symm,and_self,
      if_true,gapCost,unitExact]
    ring
  · have he' : ¬ G.Adj j i := fun h => he h.symm
    simp only [tripleRate,rate,corner,ho,hj,ho.symm,hj.symm,he,he',false_and,and_false,
      and_self,if_true,if_false,gapCost,unitExact]
    field_simp
    ring

omit [Fintype V] in
theorem pair_positive (G : SimpleGraph V) (b : ℕ) (i j : V) : 0 ≤ factorPair G b i j := by
  unfold factorPair missWeight
  split <;> positivity

end Schrijver.Circular
