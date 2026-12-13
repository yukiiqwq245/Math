import Schrijver.BlockMean

/-! # The number of ways to occupy a prescribed number of ends in every row -/
noncomputable section
namespace Schrijver.Cutset
open Real Finset Port Loop Exterior Subdivision
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
  {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open Network

def targets (g : A → V) (H : Finset A) (b : V → ℕ) :=
  H.powerset.filter fun K => ∀ i, occ g K i = b i

theorem target_mem : K ∈ targets g H b ↔ K ⊆ H ∧ ∀ i, occ g K i = b i := by
  simp [targets]

omit [Fintype V] in
theorem same_rows (h : ∀ i, atRow g K i = atRow g D i) : K = D := by
  ext a
  simpa using (show a ∈ atRow g K (g a) ↔ a ∈ atRow g D (g a) by rw [h])

theorem target_card (g : A → V) (H : Finset A) (b : V → ℕ) :
    (targets g H b).card = ∏ i, (occ g H i).choose (b i) := by
  let r := fun i => powersetCard (b i) (atRow g H i)
  have hh : (targets g H b).card = (Fintype.piFinset r).card := by
    refine card_bij (fun K _ => atRow g K) ?_ ?_ ?_
    · intro K hK
      obtain ⟨hs,hc⟩ := target_mem.mp hK
      refine Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr ⟨?_,hc i⟩
      exact filter_subset_filter _ hs
    · intro K _ D _ he
      exact same_rows (congrFun he)
    · intro f hf
      have h (i) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)
      let K := univ.biUnion f
      have hu (i) : atRow g K i = f i := by
        ext a
        rw [Network.mem_row]
        constructor
        · rintro ⟨ha,he⟩
          obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
          have hij := (Network.mem_row.mp ((h j).1 hj)).2.symm.trans he
          rwa [← hij]
        · intro ha
          exact ⟨mem_biUnion.mpr ⟨i,mem_univ _,ha⟩,(Network.mem_row.mp ((h i).1 ha)).2⟩
      refine ⟨K,target_mem.mpr ⟨?_,fun i => by rw [occ,hu]; exact (h i).2⟩,funext hu⟩
      intro a ha
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      exact (Network.mem_row.mp ((h i).1 hi)).1
  rw [hh,Fintype.card_piFinset]
  exact prod_congr rfl (fun _ _ => card_powersetCard _ _)

end Schrijver.Cutset
