import Schrijver.Boxes

/-! # Certified affine arithmetic

Range reduction is a search hint only. A failed hint returns the much
weaker elementary enclosure for a positive input. The soundness theorem
does not depend on either exponent being guessed correctly.
-/
namespace Schrijver
open Real

namespace Box
def binary (x : ℚ) : ℤ :=
  let z := (x.num.natAbs.log2 : ℤ) - (x.den.log2 : ℤ)
  if x < 2^z then z-1 else z

def steps (y : ℚ) : ℕ :=
  if y < 9/8 then 0 else if y < (9/8)^2 then 1 else if y < (9/8)^3 then 2
  else if y < (9/8)^4 then 3 else if y < (9/8)^5 then 4 else 5

def coarse (x : ℚ) : Box := ⟨-(|x|⁻¹),|x|⟩

theorem coarse_has (x : ℚ) : (coarse x).Has (log (x:ℝ)) := by
  by_cases hz : x = 0
  · subst x; simp [Has,coarse]
  have hp : 0 < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
  have a := log_le_sub_one_of_pos hp
  have b := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, Real.log_abs] at b
  rw [Real.log_abs] at a
  simp only [Has,coarse,Rat.cast_neg, Rat.cast_inv, Rat.cast_abs]
  constructor <;> linarith

def automatic (x : ℚ) : Box :=
  let b := binary x
  let k := steps (x/2^b)
  if InRange x b k then logBox x b k else coarse x

theorem automatic_has (x : ℚ) : (automatic x).Has (log (x:ℝ)) := by
  unfold automatic
  dsimp only
  split
  · exact logBox_has _ _ _ (by assumption)
  · exact coarse_has x

def Cbound : Box := ⟨22579135/100000000,22579136/100000000⟩

theorem Cbound_has : Cbound.Has (log (π/2)/2) := by
  let l : ℚ := 314159265/200000000
  let u : ℚ := 314159266/200000000
  have a := (automatic_has l).times (1/2)
  have b := (automatic_has u).times (1/2)
  have ha : 0 < (l:ℝ) := by norm_num [l]
  have hl : (l:ℝ) ≤ π/2 := by norm_num [l]; linarith [pi_gt_d20]
  have hu : π/2 ≤ (u:ℝ) := by norm_num [u]; linarith [pi_lt_d20]
  have ll : Cbound.lo ≤ (scale (1/2) (automatic l)).lo := by decide +kernel
  have uu : (scale (1/2) (automatic u)).hi ≤ Cbound.hi := by decide +kernel
  refine ⟨le_trans (Rat.cast_le.mpr ll) (le_trans a.1 ?_),
    le_trans (le_trans ?_ b.2) (Rat.cast_le.mpr uu)⟩
  · push_cast; linarith [log_le_log ha hl]
  · push_cast; linarith [log_le_log (by positivity) hu]
end Box

noncomputable section
/-- A real expression with its own proven rational enclosure. -/
structure Bound where
  val : ℝ
  box : Box
  sound : box.Has val

namespace Bound
def exactQ (x : ℚ) : Bound := ⟨x, Box.point x, Box.point_has x⟩
def logQ (x : ℚ) : Bound := ⟨log (x:ℝ), Box.automatic x, Box.automatic_has x⟩
def C : Bound := ⟨log (π/2)/2, Box.Cbound, Box.Cbound_has⟩
def plus (x y : Bound) : Bound := ⟨x.val+y.val, x.box.add y.box, x.sound.plus y.sound⟩
def minus (x y : Bound) : Bound := ⟨x.val-y.val, x.box.sub y.box, x.sound.minus y.sound⟩
def times (a : ℚ) (x : Bound) : Bound := ⟨(a:ℝ)*x.val, x.box.scale a, x.sound.times a⟩

theorem lt {x y : Bound} (h : x.box.hi < y.box.lo) : x.val < y.val := x.sound.lt y.sound h
theorem ltQ {x : Bound} {a : ℚ} (h : x.box.hi < a) : x.val < (a:ℝ) := x.sound.upper h
theorem gtQ {x : Bound} {a : ℚ} (h : a < x.box.lo) : (a:ℝ) < x.val := x.sound.lower h

theorem log_lt {x y : ℚ} (h : (Box.automatic x).hi < y) : log (x:ℝ) < (y:ℝ) :=
  (Box.automatic_has x).upper h

theorem lt_log {x y : ℚ} (h : y < (Box.automatic x).lo) : (y:ℝ) < log (x:ℝ) :=
  (Box.automatic_has x).lower h

end Bound
end
end Schrijver
