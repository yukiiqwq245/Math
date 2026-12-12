import HKV28.Edge

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-!
A finite model at one sheet. The incoming count is recorded after complementation.
For the application a sheet is the entire list of row and column configurations.
-/

structure Net (E A : Type) where
  q : E → ℕ
  x : E → A → ℕ
  y : E → A → ℕ
  w : A → ℝ
  bx : ∀ e a, x e a ≤ q e
  by' : ∀ e a, y e a ≤ q e
  pos : ∀ a, 0 < w a
  full : ∀ e i, i ≤ q e → ∀ j, j ≤ q e → ∃ a, x e a = i ∧ y e a = j

variable {E A : Type} [Fintype E] [Fintype A]

/-- An integer type for the prescribed rational law, with multiplicative
    edge factors. The identity 'balance' exactly cancels all entropy terms. -/
structure Calib (G : Net E A) where
  h : A → ℕ
  D : ℕ
  Dpos : 0 < D
  hpos : ∀ a, 0 < h a
  total : ∑ a, h a = D
  px : E → ℕ → ℝ
  u : E → ℕ → ℝ
  v : E → ℕ → ℝ
  upos : ∀ e i, 0 < u e i
  vpos : ∀ e i, 0 < v e i
  left : ∀ e i, i ≤ G.q e →
      (∑ a, if G.x e a = i then (h a : ℝ) / D else 0) = px e i
  right : ∀ e i, i ≤ G.q e →
      (∑ a, if G.y e a = i then (h a : ℝ) / D else 0) = px e i
  balance : ∀ e i, i ≤ G.q e → px e i * u e i * v e i = bin (G.q e) i
  weights : ∀ a, G.w a = (h a : ℝ) / D * ∏ e, u e (G.x e a) * v e (G.y e a)

namespace Net

variable (G : Net E A)

def compatible (a : A) := ∀ e, G.x e a = G.y e a

def contribution (a : A) := G.w a / ∏ e, bin (G.q e) (G.x e a)

def hard := ∑ a : {a // G.compatible a}, G.contribution a.val

omit [Fintype A] in
lemma contribution_pos (a : A) : 0 < G.contribution a :=
  div_pos (G.pos _) (prod_pos fun e _ => bin_pos (G.bx e a))

lemma hard_nonneg : 0 ≤ G.hard := sum_nonneg fun _ _ => (G.contribution_pos _).le

end Net
end HKV
