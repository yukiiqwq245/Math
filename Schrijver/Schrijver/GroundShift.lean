import Schrijver.MissingEnergy

/-! # The exact change of the quadratic form in a single coordinate -/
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
theorem sum_shift (f : ℝ → ℝ) (x : V → ℝ) (i : V) (w : ℝ) (S : Finset V) :
    (∑ k ∈ S, f (Function.update x i w k)) =
      (∑ k ∈ S, f (x k)) + if i ∈ S then f w - f (x i) else 0 := by
  by_cases hi : i ∈ S
  · have he : (∑ k ∈ S.erase i, f (Function.update x i w k)) =
        ∑ k ∈ S.erase i, f (x k) :=
      sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
    rw [← sum_erase_add _ _ hi,← sum_erase_add S (fun k => f (x k)) hi,he,
      Function.update_self,if_pos hi]
    ring
  rw [if_neg hi,add_zero]
  exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]

def energyTerm (G : SimpleGraph V) (x : V → ℝ) (i j : V) :=
  if G.Adj i j then (x i-x j)^2 else 0

theorem energy_sum (G : SimpleGraph V) (S : Finset V) (x : V → ℝ) :
    energy G S x = ∑ e ∈ web S, energyTerm G x e.1 e.2 := by
  rw [energy,linksOn,sum_filter]; rfl

theorem energy_erase (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) :
    energy G S x = (∑ k ∈ S, energyTerm G x i k) + energy G (S.erase i) x := by
  have hs (u v : V) : energyTerm G x u v = energyTerm G x v u := by
    rw [energyTerm,energyTerm,G.adj_comm,← neg_sub,neg_sq]
  have he := sum_web_insert (notMem_erase i S) (energyTerm G x) hs
  rw [insert_erase hi] at he
  rw [energy_sum,he,← sum_erase_add S (fun k => energyTerm G x i k) hi,
    show energyTerm G x i i = 0 by simp [energyTerm],add_zero,energy_sum]

theorem erase_missing (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) :
    energy Gᶜ S x = (∑ k ∈ lost G S i, (x i-x k)^2) + energy Gᶜ (S.erase i) x := by
  rw [energy_erase Gᶜ hi,lost,sum_filter]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  unfold energyTerm
  split <;> rfl

theorem grounded_shift (G : SimpleGraph V) (hi : i ∈ S) (x : V → ℝ) (u : ℝ) :
    grounded G S (Function.update x i (x i+u)) =
      grounded G S x + diagAt G S i * (2*u*x i + u^2) + 2*u*(∑ k ∈ lost G S i, x k) := by
  let y := Function.update x i (x i+u)
  have h1 : energy Gᶜ (S.erase i) y = energy Gᶜ (S.erase i) x := by
    exact sum_congr rfl fun e he => by
      obtain ⟨ha,hb,_⟩ := links_mem he
      unfold y
      rw [Function.update_of_ne (mem_erase.mp ha).1,Function.update_of_ne (mem_erase.mp hb).1]
  have h2 : (∑ k ∈ lost G S i, (y i-y k)^2) =
      (∑ k ∈ lost G S i, (x i-x k)^2) + (gaps G S i:ℝ)*(2*u*x i+u^2) -
        2*u*(∑ k ∈ lost G S i, x k) := by
    rw [gaps,← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    unfold y
    rw [Function.update_self,Function.update_of_ne (lost_mem.mp hk).2.1.symm]
    ring
  rw [complement_energy,complement_energy,erase_missing G hi,erase_missing G hi x,h1,h2,
    sum_shift (fun t => t^2) x i _ S,if_pos hi,diagAt]
  ring

end Schrijver.Circular
