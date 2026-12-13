import Schrijver.Model

/-! # A pigeonhole argument for rows that exchange one entry -/
noncomputable section
namespace Schrijver.Loop
open Real Finset
open scoped Classical

variable {V : Type} {B : Finset V} {R : V → Finset V}

def UniformRows (B : Finset V) (R : V → Finset V) := ∀ u ∈ B, ∀ v ∈ B, R u = R v

structure Triple (B : Finset V) (R : V → Finset V) (u w v j : V) : Prop where
  left : u ∈ B
  middle : w ∈ B
  last : v ∈ B
  first_two : u ≠ w
  first_last : u ≠ v
  last_two : w ≠ v
  missing_left : R v \ R u = {j}
  missing_middle : R v \ R w = {j}

theorem triple (hne : ¬UniformRows B R)
    (hc : ∀ v ∈ B, (R v).card+1 < B.card)
    (hd : ∀ u ∈ B, ∀ v ∈ B, R u ≠ R v → (R v \ R u).card = 1) :
    ∃ u w v j, Triple B R u w v j := by
  unfold UniformRows at hne
  push Not at hne
  obtain ⟨a,ha,b,hb,hab⟩ := hne
  by_cases hr : ∃ u ∈ B, ∃ w ∈ B, u ≠ w ∧ R u = R w
  · obtain ⟨u,hu,w,hw,huw,he⟩ := hr
    have h : ∃ v ∈ B, R u ≠ R v := by
      by_cases hx : R u = R a
      · exact ⟨b,hb,fun h => hab (hx.symm.trans h)⟩
      · exact ⟨a,ha,hx⟩
    obtain ⟨v,hv,hne⟩ := h
    obtain ⟨j,hj⟩ := card_eq_one.mp (hd u hu v hv hne)
    exact ⟨u,w,v,j,hu,hw,hv,huw,fun h => hne (congrArg R h),
      fun h => hne (he.trans (congrArg R h)),hj,by rwa [← he]⟩
  · have hs (u) : ∃ j, u ∈ B.erase a → R a \ R u = {j} := by
      by_cases hu : u ∈ B.erase a
      · have hn : R u ≠ R a := fun h => hr
          ⟨u,(mem_erase.mp hu).2,a,ha,(mem_erase.mp hu).1,h⟩
        obtain ⟨j,hj⟩ := card_eq_one.mp (hd u (mem_erase.mp hu).2 a ha hn)
        exact ⟨j,fun _ => hj⟩
      · exact ⟨a,fun h => (hu h).elim⟩
    let f := fun u => (hs u).choose
    have hf : Set.MapsTo f (↑(B.erase a) : Set V) (↑(R a) : Set V) := by
      intro u hu
      exact (mem_sdiff.mp (show f u ∈ R a \ R u from
        (hs u).choose_spec hu ▸ mem_singleton_self (f u))).1
    have ht : (R a).card < (B.erase a).card := by
      rw [card_erase_of_mem ha]
      have := hc _ ha
      omega
    obtain ⟨u,hu,w,hw,huw,hf'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht hf
    exact ⟨u,w,a,f u,(mem_erase.mp hu).2,(mem_erase.mp hw).2,ha,huw,(mem_erase.mp hu).1,
      (mem_erase.mp hw).1,(hs u).choose_spec hu, by rw [hf']; exact (hs w).choose_spec hw⟩

end Schrijver.Loop
