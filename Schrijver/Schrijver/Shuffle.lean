import Schrijver.PairExtension
import Schrijver.BlockMean

/-! # Shuffling the labels incident to each exterior vertex -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {T D : Finset (V × V)} {a b c : V × V}
  {p : V × V → V × V} {σ τ : Equiv.Perm (V × V)} {i : V}

def shuffles (T : Finset (V × V)) :=
  univ.filter fun σ : Equiv.Perm (V × V) => Stable σ T ∧ ∀ x, (σ x).2 = x.2

theorem shuffle_mem : σ ∈ shuffles T ↔ Stable σ T ∧ ∀ x, (σ x).2 = x.2 := by
  simp [shuffles]

theorem shuffle_pos (T : Finset (V × V)) : 0 < (shuffles T).card :=
  card_pos.mpr ⟨Equiv.refl _,shuffle_mem.mpr ⟨fun _ => Iff.rfl,fun _ => rfl⟩⟩

theorem flip_mem (ha : a ∈ T) (hb : b ∈ T) (hab : a.2 = b.2) :
    Equiv.swap a b ∈ shuffles T := by
  rw [shuffle_mem,Stable]
  constructor <;> intro x <;> by_cases h1 : x = a
  all_goals try subst x; simp [ha,hb,hab]
  all_goals by_cases h2 : x = b
  all_goals try subst x; simp [ha,hb,hab]
  all_goals rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem trans_mem (hs : σ ∈ shuffles T) (ht : τ ∈ shuffles T) :
    σ.trans τ ∈ shuffles T := by
  obtain ⟨h1,h2⟩ := shuffle_mem.mp hs
  obtain ⟨h3,h4⟩ := shuffle_mem.mp ht
  exact shuffle_mem.mpr ⟨fun x => (h3 _).trans (h1 x),
    fun x => (h4 _).trans (h2 x)⟩

theorem inverse_mem (hs : σ ∈ shuffles T) : σ.symm ∈ shuffles T := by
  obtain ⟨h1,h2⟩ := shuffle_mem.mp hs
  exact shuffle_mem.mpr ⟨fun x => by simpa using (h1 (σ.symm x)).symm,
    fun x => by simpa using (h2 (σ.symm x)).symm⟩

theorem shuffle_image (hs : σ ∈ shuffles T) : T.image σ = T := by
  ext x
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact ((shuffle_mem.mp hs).1 a).mpr ha
  · intro hx
    exact mem_image.mpr ⟨σ.symm x,((shuffle_mem.mp (inverse_mem hs)).1 x).mpr hx,
      σ.apply_symm_apply x⟩

def transport (p : V × V → V × V) (σ : Equiv.Perm (V × V)) (x : V × V) :=
  σ (p (σ.symm x))

omit [Fintype V] in
theorem transport_apply (p : V × V → V × V) (σ : Equiv.Perm (V × V)) (a : V × V) :
    transport p σ (σ a) = σ (p a) := by simp [transport]

theorem transport_pairs (hp : Pairs T p) (hs : σ ∈ shuffles T) :
    Pairs T (transport p σ) := by
  refine ⟨fun x => ?_,fun x => ?_⟩
  · simp only [transport,Equiv.symm_apply_apply,hp.inv _,Equiv.apply_symm_apply]
  · obtain ⟨a,rfl⟩ := σ.surjective x
    rw [transport_apply,Ne,σ.injective.eq_iff,← Ne,hp.move,(shuffle_mem.mp hs).1]

omit [Fintype V] in
theorem transport_stable (h : Stable p (D.image σ.symm)) : Stable (transport p σ) D := by
  intro x
  rw [transport]
  have hh (a : V × V) : a ∈ D.image σ.symm ↔ σ a ∈ D := by
    rw [mem_image]
    simp [Equiv.symm_apply_eq]
  simpa only [hh,Equiv.apply_symm_apply] using h (σ.symm x)

end Schrijver.Cutset
