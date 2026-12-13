import Schrijver.Collision

/-! # Expected number of loop endpoints under incidence shuffles -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {T D : Finset (V × V)} {a b c : V × V}
  {p : V × V → V × V} {σ τ : Equiv.Perm (V × V)} {i : V}

theorem group_sum (hp : Pairs T p) (hi : i ∈ T.image Prod.snd) :
    ∑ a ∈ group T i, ∑ σ ∈ shuffles T, collision a (p a) σ ≤ (shuffles T).card := by
  have h0 : (0:ℝ) < (group T i).card := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact_mod_cast card_pos.mpr (show (group T a.2).Nonempty from
      ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
  apply le_of_mul_le_mul_left _ h0
  rw [mul_sum]
  have hb (a) (ha : a ∈ group T i) :
      (↑(group T i).card:ℝ) * ∑ σ ∈ shuffles T, collision a (p a) σ ≤ (shuffles T).card :=
    (mem_filter.mp ha).2 ▸ collision_one hp (mem_filter.mp ha).1
  simpa [nsmul_eq_mul] using sum_le_sum hb

theorem group_total (hp : Pairs T p) :
    ∑ a ∈ T, ∑ σ ∈ shuffles T, collision a (p a) σ ≤
      (shuffles T).card * (extraLoops (T.image Prod.snd).card:ℝ) := by
  rw [extraLoops]
  split
  · rename_i hz
    obtain ⟨i,hi⟩ := card_eq_one.mp hz
    have hv (a) (ha : a ∈ T) : a.2 = i :=
      mem_singleton.mp (hi ▸ mem_image_of_mem Prod.snd ha : a.2 ∈ ({i} : Finset V))
    have h0 (a) (ha : a ∈ T) (σ) (hs : σ ∈ shuffles T) : collision a (p a) σ = 0 := by
      refine if_neg ?_
      intro hx
      exact (hp.move a).mpr ha (σ.injective (Prod.ext hx (by rw [(shuffle_mem.mp hs).2,
        (shuffle_mem.mp hs).2,hv a ha,hv _ (hp.member ha)])).symm)
    rw [sum_eq_zero (fun a ha => sum_eq_zero (h0 a ha)),Nat.cast_zero,mul_zero]
  rw [← sum_fiberwise_of_maps_to (s:=T) (t:=T.image Prod.snd) (g:=Prod.snd)
    (fun _ ha => mem_image_of_mem Prod.snd ha)]
  simpa only [group,sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (s:=T.image Prod.snd) (fun _ hi => group_sum hp hi)

theorem loop_sum (hp : Pairs T p) :
    ∑ σ ∈ shuffles T, ((Network.loopEnds Prod.fst (transport p σ) T).card:ℝ) ≤
      (shuffles T).card * (extraLoops (T.image Prod.snd).card:ℝ) := by
  refine le_trans (le_of_eq ?_) (group_total hp)
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ hs
  have hd : (↑(Network.loopEnds Prod.fst (transport p σ) T).card:ℝ) =
      ∑ _ ∈ Network.loopEnds Prod.fst (transport p σ) T, (1:ℝ) := by simp
  rw [hd,Network.loopEnds,sum_filter]
  nth_rw 1 [← shuffle_image hs]
  rw [sum_image σ.injective.injOn]
  simp only [transport_apply,collision]

end Schrijver.Cutset
