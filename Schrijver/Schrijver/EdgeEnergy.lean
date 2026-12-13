import Schrijver.CosineSlope
import Schrijver.MarginalIntegral

/-! # Strong log-concavity of the cosine product -/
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

def linksOn (G : SimpleGraph V) (S : Finset V) :=
  (web S).filter (fun e => G.Adj e.1 e.2)

def energy (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :=
  ∑ e ∈ linksOn G S, (x e.1 - x e.2)^2

def Controls (G : SimpleGraph V) (S : Finset V) (i j : V) (r : ℝ) :=
  ∀ x, (x i-x j)^2 ≤ r * energy G S x

theorem links_mem {e : V × V} (h : e ∈ linksOn G S) :
    e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧ G.Adj e.1 e.2 := by
  obtain ⟨he,hh⟩ := mem_filter.mp h
  obtain ⟨h1,h2,h3⟩ := mem_web he
  exact ⟨h1,h2,h3,hh⟩

theorem form_edges (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :
    form G S x = ∏ e ∈ linksOn G S, cos (x e.1-x e.2) := by
  rw [linksOn,prod_filter]; rfl

theorem log_edges (G : SimpleGraph V) (h : short S x) :
    log (form G S x) = ∑ e ∈ linksOn G S, log (cos (x e.1 - x e.2)) := by
  rw [form_edges,Real.log_prod]
  exact fun e he => (short_cos h (links_mem he).1 (links_mem he).2.1).ne'

omit [Fintype V] in
theorem blend_gap (a b : ℝ) (x y : V → ℝ) (i j : V) :
    blend a b x y i - blend a b x y j = a*(x i-x j) + b*(y i-y j) := by
  unfold blend; ring

omit [Fintype V] in
theorem short_blend (hx : short S x) (hy : short S y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b = 1) : short S (blend a b x y) := by
  intro i hi j hj
  rw [blend_gap]
  exact abs_lt.mpr (blend_mem (abs_lt.mp (hx _ hi _ hj)) (abs_lt.mp (hy _ hi _ hj)) ha hb he)

theorem form_log_mix (G : SimpleGraph V) (hx : short S x) (hy : short S y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    a*log (form G S x) + b*log (form G S y) + a*b/2 * energy G S (x-y) ≤
    log (form G S (blend a b x y)) := by
  rw [log_edges G hx,log_edges G hy,log_edges G (short_blend hx hy ha hb he),energy,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun e hu => ?_
  obtain ⟨hi,hj,_⟩ := links_mem hu
  rw [blend_gap,Pi.sub_apply,Pi.sub_apply,show x e.1-y e.1-(x e.2-y e.2) =
      (x e.1-x e.2)-(y e.1-y e.2) by ring]
  exact log_cosine_mix (abs_lt.mp (hx _ hi _ hj)) (abs_lt.mp (hy _ hi _ hj)) ha hb he

end Schrijver.Circular
