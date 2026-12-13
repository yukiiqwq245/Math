import Schrijver.Positions
import Schrijver.Targets

/-! # Placing the labels on any set of ends with the required profile -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S U R B W : Finset V}
  {X Y : Row V} {i j : V} {d : ℕ} {D K H T J : Finset (V × V)}
  {m : Sys V} {p q κ : V × V → V × V} {σ : Equiv.Perm (V × V)}

@[reducible] local instance placeDec : DecidableEq (V × V) := fun a b => Classical.propDecidable (a = b)

open Network

def profile (T : Finset (V × V)) := fun i => (group T i).card

theorem Places.respects (h : Places T H κ) : T.image κ ∈ targets Prod.fst H (Cutset.profile T) :=
  target_mem.mpr ⟨h.toInjection.on_subset le_rfl,fun i => by rw [occ_eq,h.profile]; rfl⟩

theorem realize (hk : K ∈ targets Prod.fst H (Cutset.profile T)) :
    ∃ κ, Places T H κ ∧ T.image κ = K := by
  obtain ⟨hk,h⟩ := target_mem.mp hk
  have he (i) : (group T i).card = (rows K i).card := by
    rw [← occ_eq,h]; rfl
  let e := fun i => Finset.equivOfCardEq (he i)
  have ht (a : V × V) (ha : a ∈ T) : a ∈ group T a.2 := mem_filter.mpr ⟨ha,rfl⟩
  let κ := fun a : V × V => if ha : a ∈ T then (a.2,(e a.2 ⟨a,ht a ha⟩).val) else a
  have hm (a) (ha : a ∈ T) : κ a ∈ K := by
    simp only [κ,dif_pos ha]
    exact mem_rows.mp (e a.2 ⟨a,ht a ha⟩).property
  have hi : Set.InjOn κ (↑T : Set (V × V)) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb heq
    change (a,i) ∈ T at ha
    change (b,j) ∈ T at hb
    simp only [κ,dif_pos ha,dif_pos hb,Prod.mk.injEq] at heq
    obtain ⟨rfl,h'⟩ := heq
    exact congrArg Subtype.val ((e i).injective (Subtype.ext h'))
  refine ⟨κ,⟨⟨fun a ha => hk (hm a ha),hi⟩,fun a ha => by simp [κ,ha]⟩,?_⟩
  apply Subset.antisymm (image_subset_iff.mpr hm)
  rintro ⟨i,j⟩ hj
  obtain ⟨⟨⟨a,t⟩,ha⟩,heq⟩ := (e i).surjective ⟨j,mem_rows.mpr hj⟩
  obtain ⟨ha,hti⟩ := mem_filter.mp ha
  change t = i at hti
  subst t
  refine mem_image.mpr ⟨(a,i),ha,?_⟩
  simp only [κ,dif_pos ha]
  exact Prod.ext rfl (congrArg Subtype.val heq)

end Schrijver.Cutset
