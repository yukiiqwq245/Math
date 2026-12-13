import Schrijver.Shuffle

/-! # A double count for repeated inner endpoints -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {T D : Finset (V × V)} {a b c : V × V}
  {p : V × V → V × V} {σ τ : Equiv.Perm (V × V)} {i : V}

def group (T : Finset (V × V)) (i : V) := T.filter fun a => a.2 = i

def collision (a c : V × V) (σ : Equiv.Perm (V × V)) : ℝ :=
  if (σ a).1 = (σ c).1 then 1 else 0

theorem equally_many (ha : a ∈ T) (hb : b ∈ T) (hab : a.2 = b.2) (hac : a.2 ≠ c.2) :
    ∑ σ ∈ shuffles T, collision a c σ = ∑ σ ∈ shuffles T, collision b c σ := by
  let τ := Equiv.swap a b
  have ht : τ ∈ shuffles T := flip_mem ha hb hab
  have hc : τ c = c := Equiv.swap_apply_of_ne_of_ne
    (fun h => hac (congrArg Prod.snd h.symm))
    (fun h => hac (hab.trans (congrArg Prod.snd h.symm)))
  have he (σ : Equiv.Perm (V × V)) : τ.trans (τ.trans σ) = σ := by
    ext x : 1
    simp [τ]
  refine sum_bij' (fun σ _ => τ.trans σ) (fun σ _ => τ.trans σ)
    (fun _ h => trans_mem ht h) (fun _ h => trans_mem ht h)
    (fun σ _ => he σ) (fun σ _ => he σ) ?_
  intro σ _
  simp only [collision,Equiv.trans_apply,hc,show τ b = a from Equiv.swap_apply_right a b]

theorem at_most_one (hs : σ ∈ shuffles T) (c : V × V) (i : V) :
    ∑ a ∈ group T i, collision a c σ ≤ 1 := by
  let x : V × V := σ.symm ((σ c).1,i)
  have ht : ∑ a ∈ group T i, collision a c σ =
      ∑ a ∈ group T i, if a = x then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro a ha
    have he : (σ a).2 = i := ((shuffle_mem.mp hs).2 a).trans (mem_filter.mp ha).2
    have hx : (σ a).1 = (σ c).1 ↔ a = x := by
      conv_rhs => rw [← σ.injective.eq_iff,show σ x = ((σ c).1,i) from σ.apply_symm_apply _]
      exact ⟨fun h => Prod.ext h he,fun h => by rw [h]⟩
    simp only [collision,hx]
  rw [ht,sum_ite_eq']
  split <;> norm_num

theorem collision_one (hp : Pairs T p) (ha : a ∈ T) :
    ((group T a.2).card:ℝ)*(∑ σ ∈ shuffles T, collision a (p a) σ) ≤ (shuffles T).card := by
  by_cases hh : a.2 = (p a).2
  · have h0 : ∀ σ ∈ shuffles T, collision a (p a) σ = 0 := by
      intro σ hs
      refine if_neg ?_
      intro hx
      exact (hp.move a).mpr ha (σ.injective (Prod.ext hx (by rw [(shuffle_mem.mp hs).2,
        (shuffle_mem.mp hs).2,hh])).symm)
    rw [sum_eq_zero h0,mul_zero]
    exact Nat.cast_nonneg _
  rw [← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ b ∈ group T a.2, ∑ σ ∈ shuffles T, collision b (p a) σ := by
      refine sum_congr rfl fun b hb => equally_many ha (mem_filter.mp hb).1
        (mem_filter.mp hb).2.symm hh
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum (s:=shuffles T) (fun σ hs => at_most_one hs (p a) a.2)

end Schrijver.Cutset
