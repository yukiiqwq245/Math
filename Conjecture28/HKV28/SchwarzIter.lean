import HKV28.Scores

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! A separate Schwarz estimate at each shell, without a logarithm branch. -/

abbrev Levels := ℕ → ℂ
def InPolydisk (z : Levels) := ∀ i, ‖z i‖ < 1
def Separate (f : Levels → ℂ) :=
  ∀ z, InPolydisk z → ∀ i, DifferentiableOn ℂ (fun x => f (Function.update z i x)) (Metric.ball 0 1)

lemma InPolydisk.update {z : Levels} (h : InPolydisk z) (i : ℕ) {x : ℂ}
    (hx : x ∈ Metric.ball 0 1) : InPolydisk (Function.update z i x) := by
  intro j
  by_cases hji : j = i
  · simpa [hji] using hx
  · simpa [hji] using h j

lemma multi_schwarz (f : Levels → ℂ) (hd : Separate f) {B : ℝ}
    (hB : ∀ z, InPolydisk z → ‖f z‖ ≤ B) (d : ℕ)
    (h0 : ∀ z, InPolydisk z → ∀ i < d, z i = 0 → f z = 0)
    {t : ℝ} (ht : 0 ≤ t) (z : Levels) (hz : InPolydisk z) (htz : ∀ i < d, ‖z i‖ ≤ t) :
    ‖f z‖ ≤ B * t^d := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB z hz)
  induction d generalizing z with
  | zero => simpa using hB z hz
  | succ d ih =>
    let F := fun x => f (Function.update z d x)
    have hz0 : F 0 = 0 := h0 _ (hz.update d (by simp)) d (by omega) (by simp)
    have hu : Set.MapsTo F (Metric.ball 0 1) (Metric.closedBall (F 0) (B*t^d)) := by
      intro x hx
      rw [Metric.mem_closedBall,hz0,dist_zero_right]
      refine ih (fun v hv i hi => h0 v hv i (by omega)) _ (hz.update d hx) ?_
      intro i hi
      rw [Function.update_of_ne (show i ≠ d by omega)]
      exact htz i (by omega)
    have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd z hz d) hu
      (show z d ∈ Metric.ball (0:ℂ) 1 by simpa using hz d)
    change dist (F (z d)) (F 0) ≤ _ at hh
    have he : F (z d) = f z := by simp [F]
    rw [he,hz0,dist_zero_right,div_one,dist_zero_right] at hh
    rw [pow_succ,← mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (htz d (by omega)) (by positivity))

/-- Level zero is kept fixed. Each nontrivial shell controls two successive levels. -/
def vary {E S : Type} (r : S → ℕ) (a : Port E S → ℝ) (z : Levels) (p : Port E S) : ℂ :=
  if r p.2 = 0 then (a p:ℂ) else z ((r p.2 - 1)/2)

lemma vary_zero {E S : Type} (r : S → ℕ) (a : Port E S → ℝ) (z : Levels)
    (i : ℕ) (hi : z i = 0) (p : Port E S)
    (h : r p.2 = 2*i+1 ∨ r p.2 = 2*i+2) : vary r a z p = 0 := by
  rw [vary,if_neg (by omega),show (r p.2-1)/2 = i by omega,hi]

lemma vary_eq {E S : Type} (r : S → ℕ) (a : Port E S → ℝ) (x : ℝ)
    (ha : ∀ p, r p.2 ≠ 0 → a p = x) :
    vary r a (fun _ => (x:ℂ)) = Net.complexify a := by
  funext p
  unfold vary Net.complexify
  split
  · rfl
  · next h => rw [ha p h]

lemma vary_in {E S : Type} {r : S → ℕ} {a : Port E S → ℝ} {z : Levels} {t : ℝ}
    (hz : InPolydisk z) (ha : ∀ p, |a p| ≤ t) (ht : t < 1)
    (p : Port E S) : ‖vary r a z p‖ < 1 := by
  rw [vary]
  split
  · simpa using (ha p).trans_lt ht
  · exact hz _

lemma vary_diff {E S : Type} (r : S → ℕ) (a : Port E S → ℝ)
    (z : Levels) (i : ℕ) (x : ℂ) (p : Port E S) :
    DifferentiableAt ℂ (fun y => vary r a (Function.update z i y) p) x := by
  by_cases h : (r p.2 - 1)/2 = i <;> by_cases h' : r p.2 = 0 <;>
    simp [vary,h,h']

namespace Net

variable {E S T A : Type} [Fintype E] [Fintype S] [Fintype T] [Fintype A]
    [DecidableEq E] [DecidableEq S] [DecidableEq T] (G : Net E A) (π : Wiring E S)

def totalQ := ∑ e, G.q e
def B (t : ℝ) := (G.totalQ:ℝ)/(1-t)
def eps (t : ℝ) (d : ℕ) := (G.B t + G.B t)*t^d

omit [DecidableEq E] [Fintype A] in
lemma B_nonneg {t : ℝ} (ht : t < 1) : 0 ≤ G.B t :=
  div_nonneg (Nat.cast_nonneg _) (by linarith)

omit [DecidableEq E] [Fintype A] in
lemma eps_nonneg {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) (d : ℕ) : 0 ≤ G.eps t d :=
  mul_nonneg (add_nonneg (G.B_nonneg ht) (G.B_nonneg ht)) (pow_nonneg h0 _)

omit [DecidableEq E] [Fintype A] [Fintype S] [DecidableEq S] in
lemma width_bound (p : Port E S) {t : ℝ} (ht : t < 1) :
    (G.width p:ℝ)/(1-t) ≤ G.B t :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (single_le_sum (f:=G.q) (fun _ _ => Nat.zero_le _) (mem_univ p.1)))
    (by linarith)

lemma slope_bound (h : G.sound) {a : Port E S → ℝ} {t : ℝ}
    (ht : t < 1) (ha : ∀ p, |a p| ≤ t) (p : Port E S) :
    |G.slopeP π a p| ≤ G.B t := by
  refine (Complex.abs_re_le_norm _).trans
    ((G.score_bound π h (complexify a) ?_ p ht ?_).trans (G.width_bound p ht))
  · intro j; simpa [complexify] using (ha j).trans_lt ht
  · simpa [complexify] using ha p

lemma score_separate (h : G.sound) (r : S → ℕ) (p : Port E S) {a : Port E S → ℝ} {t : ℝ}
    (ht : t < 1) (ha : ∀ p, |a p| ≤ t) :
    Separate (fun z => G.score π (vary r a z) p) := by
  intro z hz i x hx
  exact (G.score_diff π h p (fun y => vary r a (Function.update z i y))
    (vary_diff r a z i x) (vary_in (hz.update i hx) ha ht)).differentiableWithinAt

lemma score_vary (h : G.sound) {r : S → ℕ} {p : Port E S} (hp : r p.2 = 0)
    {a : Port E S → ℝ} {t : ℝ} (ht : t < 1) (ha : ∀ p, |a p| ≤ t)
    {z : Levels} (hz : InPolydisk z) :
    ‖G.score π (vary r a z) p‖ ≤ G.B t := by
  refine (G.score_bound π h _ (vary_in hz ha ht) p ht ?_).trans (G.width_bound p ht)
  simpa [vary,hp] using ha p

theorem slope_close (σ : Wiring E T) (h : G.sound)
    (r : S → ℕ) (s : T → ℕ) (p : Port E S) (q : Port E T) (hp : r p.2 = 0) (hq : s q.2 = 0)
    (a : Port E S → ℝ) (b : Port E T → ℝ) {t x : ℝ} (ht : t < 1)
    (hx : |x| ≤ t) (ha : ∀ p, |a p| ≤ t) (hb : ∀ p, |b p| ≤ t)
    (ha' : ∀ p, r p.2 ≠ 0 → a p = x) (hb' : ∀ p, s p.2 ≠ 0 → b p = x)
    (d : ℕ) (hs : ∀ z, InPolydisk z → ∀ i < d, z i = 0 →
      G.score π (vary r a z) p = G.score σ (vary s b z) q) :
    |G.slopeP π a p - G.slopeP σ b q| ≤ G.eps t d := by
  let f := fun z => G.score π (vary r a z) p - G.score σ (vary s b z) q
  have hd : Separate f :=
    fun z hz i => (G.score_separate π h r p ht ha z hz i).sub (G.score_separate σ h s q ht hb z hz i)
  have hB : ∀ z, InPolydisk z → ‖f z‖ ≤ G.B t + G.B t :=
    fun z hz => (norm_sub_le _ _).trans (add_le_add (G.score_vary π h hp ht ha hz)
      (G.score_vary σ h hq ht hb hz))
  have h0 : ∀ z, InPolydisk z → ∀ i < d, z i = 0 → f z = 0 :=
    fun z hz i hi he => sub_eq_zero.mpr (hs z hz i hi he)
  have he := multi_schwarz f hd hB d h0 ((abs_nonneg x).trans hx)
    (fun _ => (x:ℂ)) (fun _ => by simpa using hx.trans_lt ht) (fun _ _ => by simpa using hx)
  unfold f at he
  rw [vary_eq r _ x ha',vary_eq s _ x hb'] at he
  exact (Complex.abs_re_le_norm _).trans he

end Net
end HKV
