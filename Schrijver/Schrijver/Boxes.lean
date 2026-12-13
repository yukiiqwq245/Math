import Schrijver.LogBounds

/-! # Rational enclosures with kernel-checked endpoints

For a positive rational input only the range-reduction exponents are
supplied by the caller. Both the range and the asserted bounds are checked.
-/
open Real
namespace Schrijver
structure Box where
  lo : ℚ
  hi : ℚ

namespace Box
def Has (r : Box) (x : ℝ) : Prop := (r.lo:ℝ) ≤ x ∧ x ≤ r.hi

def point (x : ℚ) : Box := ⟨x,x⟩
def add (r s : Box) : Box := ⟨r.lo+s.lo, r.hi+s.hi⟩
def sub (r s : Box) : Box := ⟨r.lo-s.hi, r.hi-s.lo⟩
def scale (a : ℚ) (r : Box) : Box :=
  if 0 ≤ a then ⟨a*r.lo,a*r.hi⟩ else ⟨a*r.hi,a*r.lo⟩

variable {x y : ℝ} {r s : Box}

theorem point_has (a : ℚ) : (point a).Has a := ⟨le_rfl,le_rfl⟩

theorem Has.plus (hr : r.Has x) (hs : s.Has y) : (r.add s).Has (x+y) := by
  simp only [Has, add, Rat.cast_add]
  exact ⟨add_le_add hr.1 hs.1,add_le_add hr.2 hs.2⟩

theorem Has.minus (hr : r.Has x) (hs : s.Has y) : (r.sub s).Has (x-y) := by
  simp only [Has, sub, Rat.cast_sub]
  exact ⟨sub_le_sub hr.1 hs.2,sub_le_sub hr.2 hs.1⟩

theorem Has.times (hr : r.Has x) (a : ℚ) : (scale a r).Has ((a:ℝ)*x) := by
  by_cases h : 0 ≤ a
  · have h' : (0:ℝ) ≤ a := Rat.cast_nonneg.mpr h
    simp only [Has,scale,if_pos h,Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left hr.1 h',mul_le_mul_of_nonneg_left hr.2 h'⟩
  · have h' : (a:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    simp only [Has,scale,if_neg h,Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left hr.2 h',mul_le_mul_of_nonpos_left hr.1 h'⟩

theorem Has.widen (hr : r.Has x) (h : s.lo ≤ r.lo ∧ r.hi ≤ s.hi) :
    s.Has x :=
  ⟨le_trans (Rat.cast_le.mpr h.1) hr.1,le_trans hr.2 (Rat.cast_le.mpr h.2)⟩

theorem Has.lt (hr : r.Has x) (hs : s.Has y) (h : r.hi < s.lo) : x < y :=
  lt_of_le_of_lt hr.2 (lt_of_lt_of_le (Rat.cast_lt.mpr h) hs.1)

theorem Has.upper (hr : r.Has x) {a : ℚ} (h : r.hi < a) : x < (a:ℝ) :=
  hr.2.trans_lt (Rat.cast_lt.mpr h)

theorem Has.lower (hr : r.Has x) {a : ℚ} (h : a < r.lo) : (a:ℝ) < x :=
  (Rat.cast_lt.mpr h).trans_le hr.1

def short (u : ℚ) : Box :=
  let t := (u-1)/(u+1)
  let b := 2*t*(15-4*t^2)/(3*(5-3*t^2))
  ⟨b,b+t^7/20⟩

theorem short_has {u : ℚ} (hu : 1 ≤ u ∧ u ≤ 11/9) : (short u).Has (log (u:ℝ)) := by
  have ha : 1 ≤ (u:ℝ) := by exact_mod_cast hu.1
  have hb : (u:ℝ) ≤ 11/9 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hu.2
  let t := ((u:ℝ)-1)/(u+1)
  have hd : (0:ℝ) < u+1 := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have he : t ≤ 1/10 := (div_le_iff₀ hd).mpr (by linarith)
  have eq : LogBounds.odds t = log (u : ℝ) := by
    rw [LogBounds.odds,← log_div (by linarith) (by linarith)]
    congr 1
    rw [div_eq_iff (by linarith)]
    dsimp [t]
    field_simp
    ring
  rw [← eq]
  simp only [Has,short]
  push_cast
  exact LogBounds.bracket ht he

def alpha : Box := ⟨6931471803/10000000000,6931471808/10000000000⟩
def beta : Box := short (9/8)

theorem alpha_has : alpha.Has (log 2) := by
  norm_num [alpha,Has]
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
theorem beta_has : beta.Has (log ((9:ℝ)/8)) := by
  simpa [beta] using short_has (u:=9/8) (by norm_num)

def mant (x : ℚ) (b : ℤ) (k : ℕ) := x / (2^b*(9/8)^k)
def logBox (x : ℚ) (b : ℤ) (k : ℕ) : Box :=
  ((alpha.scale b).add (beta.scale k)).add (short (mant x b k))

def InRange (x : ℚ) (b : ℤ) (k : ℕ) : Prop :=
  1 ≤ mant x b k ∧ mant x b k ≤ 11/9
instance (x : ℚ) (b : ℤ) (k : ℕ) : Decidable (InRange x b k) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem logBox_has (x : ℚ) (b : ℤ) (k : ℕ) (h : InRange x b k) :
    (logBox x b k).Has (log (x:ℝ)) := by
  have ht := ((alpha_has.times b).plus (beta_has.times k)).plus (short_has h)
  have hm : (1:ℝ) ≤ (mant x b k:ℝ) := by exact_mod_cast h.1
  have h2 : (0:ℝ) < 2^b := by positivity
  have h9 : (0:ℝ) < (9/8)^k := by positivity
  have hw : (x:ℝ) = 2^b*(9/8)^k*(mant x b k:ℝ) := by
    simp only [mant, Rat.cast_div, Rat.cast_mul, Rat.cast_zpow, Rat.cast_pow, Rat.cast_ofNat]
    rw [mul_div_cancel₀ _ (mul_pos h2 h9).ne']
  push_cast at ht
  rw [hw, log_mul (mul_pos h2 h9).ne' (by linarith), log_mul h2.ne' h9.ne',
    log_zpow, log_pow]
  exact ht

def narrow (r : Box) (l h : ℚ) : Prop := l ≤ r.lo ∧ r.hi ≤ h
instance (r : Box) (l h : ℚ) : Decidable (r.narrow l h) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem log_bounds (x : ℚ) (b : ℤ) (k : ℕ) (l h : ℚ) (he : InRange x b k)
    (hw : (logBox x b k).narrow l h) : Box.Has ⟨l,h⟩ (log (x : ℝ)) :=
  (logBox_has x b k he).widen hw

end Box
end Schrijver
