import Schrijver.UniformI

/-! # A uniform inverse-square tail for cliques of order at least twenty-one -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

theorem rate_decay (hm : 18 ≤ m) :
    (((m:ℝ)+3)^2) * (101/100 * tailRate m 4) ≤ 3/100 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [tailRate]
  | succ n hn ih =>
    apply le_trans _ ih
    rw [tailRate,tailRate,Nat.cast_succ,pow_succ (1/2:ℝ) n]
    have hh : 18 ≤ (n:ℝ) := by exact_mod_cast hn
    have ht : ((n:ℝ)+1+3)^2 * (n+1+2) ≤ 2 * (n+3)^2 * (n+2) := by
      rw [← sub_nonneg]
      generalize (n:ℝ) = r at *
      obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hh
      ring_nf
      positivity
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1/2:ℝ)^n)]

theorem outside_clique (hi : i ∈ S) (hs : 21 ≤ S.card) :
    costOutside ⊤ S i ≤ scale S.card * (3/(100*(S.card:ℝ)^2)) := by
  let b := S.card-3
  have he : S.card = b+3 := by unfold b; omega
  have hb : 18 ≤ b := by omega
  have hb' : 18 ≤ (b:ℝ) := by exact_mod_cast hb
  have hq : (4:ℝ)^2 ≤ b := by linarith
  refine (clique_recur_cost (A:=101/100) hi he (by omega) (by norm_num) hq
    (by norm_num) ?_).trans (mul_le_mul_of_nonneg_left ?_ (scale_pos _).le)
  · intro U hu
    rw [← hu]; exact fifteen_I (by omega)
  rw [he,Nat.cast_add,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  linarith only [rate_decay hb]

end Schrijver.Circular
