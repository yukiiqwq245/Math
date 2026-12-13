import Schrijver.PinnedAverage
import Schrijver.SplitResponse

/-! # Reassigning the outer flags preserves the response when row counts agree -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

structure Places (T H : Finset (V × V)) (κ : V × V → V × V) : Prop
    extends Injection T H κ where
  side : ∀ a ∈ T, (κ a).1 = a.2

theorem Places.reverse (h : Places T H κ) (hs : σ ∈ shuffles T) :
    Places T H (reflect κ σ) := by
  have ht (a) (ha : a ∈ T) : σ.symm a ∈ T := ((shuffle_mem.mp (inverse_mem hs)).1 a).mpr ha
  exact ⟨⟨fun a ha => h.maps _ (ht _ ha),fun a ha b hb he =>
    σ.symm.injective (h.one (ht _ ha) (ht _ hb) he)⟩,fun a ha =>
      (h.side _ (ht _ ha)).trans ((shuffle_mem.mp (inverse_mem hs)).2 _)⟩

theorem Places.change (h : Places T H κ) (hd : D ⊆ T) (i : V) :
    (rows (D.image κ) i).card = (group D i).card := by
  rw [← row_count]
  have hf : ((D.image κ).filter fun a => a.1 = i) = (group D i).image κ := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha,hh⟩ := mem_filter.mp ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,(h.side _ (hd hb)).symm.trans hh⟩,rfl⟩
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_image_of_mem κ hb,(h.side _ (hd hb)).trans he⟩
  rw [hf,card_image_of_injOn (h.one.mono (show ↑(group D i) ⊆ (↑T : Set (V × V))
    from fun _ ha => hd (mem_filter.mp ha).1))]

theorem Places.profile (h : Places T H κ) (i : V) :
    (rows (T.image κ) i).card = (group T i).card := h.change le_rfl i

structure Division (G : SimpleGraph V) (U R : Finset V) : Prop where
  sep : Disjoint U R
  filled : ∀ i ∈ U, ∀ j ∈ nbr G i, j ∈ U ∪ R

theorem Division.swap (h : Division G U R) :
    Places (Subdivision.boundary G U) (Subdivision.boundary G R) Prod.swap := by
  refine ⟨⟨?_,(show Function.Injective (@Prod.swap V V) from fun a b he => by simpa using congrArg Prod.swap he).injOn⟩,fun a _ => rfl⟩
  rintro ⟨i,j⟩ hh
  obtain ⟨he,hi,hj⟩ := boundary_mem.mp hh
  exact boundary_mem.mpr ⟨he.symm,
    (mem_union.mp (h.filled i hi j (mem_nbr.mpr he))).resolve_left hj,
    disjoint_left.mp h.sep hi⟩

theorem Division.place (h : Division G U R) (he : EvenDegrees G)
    (hk : Places (Subdivision.boundary G U) (Subdivision.boundary G R) κ) :
    F G (U ∪ R) ≤ ∑ D ∈ (Subdivision.boundary G U).powerset,
      response G U D * response G R (D.image κ) := by
  refine (split_response he h.sep).trans_eq ?_
  refine sum_congr rfl fun D hd => ?_
  have hh := mem_powerset.mp hd
  rw [same_counts (h.swap.toInjection.on_subset hh) (hk.toInjection.on_subset hh)
    (fun i => (h.swap.change hh i).trans (hk.change hh i).symm)]

end Schrijver.Cutset
