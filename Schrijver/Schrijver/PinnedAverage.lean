import Schrijver.BlockAverage
import Schrijver.Opposite
import Schrijver.Discount

/-! # A uniform estimate conditional on the occupied exterior positions -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance decPinned : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

theorem shuffle_img (hs : σ ∈ shuffles T) : T.image σ = T := by
  convert! shuffle_image hs using 1
  ext x
  simp

omit [Fintype V] in
theorem transported (h : Stable p (D.image σ.symm)) : Stable (transport p σ) D := by
  apply transport_stable
  convert! h using 1
  ext x
  simp

def loadMass (G : SimpleGraph V) (U : Finset V) (q κ : V × V → V × V) :=
  ∑ D ∈ (Subdivision.boundary G U).powerset, if Stable q (D.image κ) then response G U D else 0

theorem load_bound (hp : Pairs (Subdivision.boundary G U) p)
    (hs : ∀ D ⊆ Subdivision.boundary G U, Stable q (D.image κ) → Stable p D) :
    loadMass G U q κ ≤ factor (Stable q ((Subdivision.boundary G U).image κ)) *
      Network.attachedMass G U (Subdivision.boundary G U) p := by
  rw [mass_eq]
  refine pair_compl hp (P:=fun D => Stable q (D.image κ)) (fun _ _ => response_nn _ _ _)
    (fun D hd => ?_) hs (fun D hd h1 h2 => ?_)
  · have ho := opp_response hd
    convert! ho using 2
    ext x
    simp
  · have h0 : D ∪ (Subdivision.boundary G U \ D) = Subdivision.boundary G U := by
      ext x
      have hh : x ∈ D → x ∈ Subdivision.boundary G U := fun h => hd h
      simp only [mem_union,mem_sdiff]
      tauto
    have hj := h1.union h2
    rw [← image_union,h0] at hj
    exact hj

def reflect (κ : V × V → V × V) (σ : Equiv.Perm (V × V)) (a : V × V) := κ (σ.symm a)

theorem load_shuffle (hp : Pairs (Subdivision.boundary G U) p)
    (hs : ∀ D ⊆ Subdivision.boundary G U, Stable q (D.image κ) → Stable p D)
    (hσ : σ ∈ shuffles (Subdivision.boundary G U)) :
    loadMass G U q (reflect κ σ) ≤ factor (Stable q ((Subdivision.boundary G U).image κ)) *
      Network.attachedMass G U (Subdivision.boundary G U) (transport p σ) := by
  have h0 : (Subdivision.boundary G U).image (reflect κ σ) = (Subdivision.boundary G U).image κ := by
    rw [show reflect κ σ = κ ∘ σ.symm from rfl,← image_image,shuffle_img (inverse_mem hσ)]
  have h1 (D) (hd : D ⊆ Subdivision.boundary G U) (hh : Stable q (D.image (reflect κ σ))) :
      Stable (transport p σ) D := by
    refine transported (hs _ ?_ ?_)
    · exact (image_mono σ.symm hd).trans (shuffle_img (inverse_mem hσ)).le
    · rwa [image_image]
  simpa only [h0] using load_bound (transport_pairs hp hσ) h1

theorem load_average (h : DenseBlock G S B W d) (he : EvenDegrees G) (hc : G.Preconnected)
    (hz : cutSize G B W ≠ 0) (hq : Pairs H q) (hk : Injection (Subdivision.boundary G (B ∪ W)) H κ) :
    ∑ σ ∈ shuffles (Subdivision.boundary G (B ∪ W)), loadMass G (B ∪ W) q (reflect κ σ) ≤
      factor (Stable q ((Subdivision.boundary G (B ∪ W)).image κ)) *
      ((shuffles (Subdivision.boundary G (B ∪ W))).card *
        exp (fullValue G (B ∪ W) + penalty G B W d)) := by
  have ht : Even (Subdivision.boundary G (B ∪ W)).card := by
    rw [BlockEnd.cut_card h.toTwinSet]
    exact h.cut_even he
  obtain ⟨p,hp,hs⟩ := pin_pairs ht hk hq
  exact (sum_le_sum (fun _ hσ => load_shuffle hp hs hσ)).trans (by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (block_average h he hc hz hp) (factor_nonneg _))

end Schrijver.Cutset
