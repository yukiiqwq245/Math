import HKV28.Switch

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

/-! Packing separated bad ports and bounding the fraction of exceptional centers. -/
namespace Path

variable {E S : Type} [DecidableEq E] [DecidableEq S] [Fintype E] [Fintype S]
    (π : Wiring E S)

def bad (L : ℕ) := univ.filter (Bad π L)
def poor (L : ℕ) := univ.filter (fun x => ¬ GoodAt π L x)
def sizeW (E : Type) [DecidableEq E] [Fintype E] (L : ℕ) :=
  (words (E:=E) L).card

@[simp] lemma mem_bad (L : ℕ) (p : Port E S) : p ∈ bad π L ↔ Bad π L p := by simp [bad]
omit [Fintype E] in
@[simp] lemma mem_poor (L : ℕ) (s : S) : s ∈ poor π L ↔ ¬GoodAt π L s := by simp [poor]

lemma poor_bound (L : ℕ) :
    (poor π L).card ≤ (bad π L).card * sizeW E L := by
  have hs : poor π L ⊆ (bad π L).biUnion (fun p => ball π L p.2) := by
    intro s h
    have hg := (mem_poor _ _ _).mp h
    unfold GoodAt at hg
    push Not at hg
    obtain ⟨p,hp,hb⟩ := hg
    exact mem_biUnion.mpr ⟨p,(mem_bad _ _ _).mpr hb,
      (mem_ball _ _ _ _).mpr ((level_symm π L p.2 s).trans_le hp)⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum fun p _ => ball_card π p.2 L).trans (by simp [sizeW])

omit [Fintype S] [Fintype E] in
lemma sep_insert (L : ℕ) {U : Finset (Port E S)} {p : Port E S}
    (hu : separated π L U) (hp : ∀ q ∈ U, L < level π L q.2 p.2) :
    separated π L (insert p U) := by
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl|ha <;> rcases mem_insert.mp hj with rfl|hb
  · exact (hij rfl).elim
  · rw [level_symm]; exact hp j hb
  · exact hp i ha
  · exact hu _ ha _ hb hij

theorem pack (L R : ℕ) :
    ∃ U ⊆ bad π L, separated π R U ∧
      (bad π L).card ≤ U.card * (Fintype.card E * sizeW E R) := by
  let C := (bad π L).powerset.filter (separated π R)
  have h0 : ∅ ∈ C := by simp [C,separated]
  obtain ⟨U,hU,hmax⟩ := C.exists_max_image Finset.card ⟨∅,h0⟩
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hU
  have hu := mem_powerset.mp hsub
  have hnear (p : Port E S) (hp : p ∈ bad π L) : ∃ q ∈ U, level π R q.2 p.2 ≤ R := by
    by_contra! h
    have hn : p ∉ U := fun he => by simpa using h p he
    have hh : insert p U ∈ C := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hp hu),sep_insert π R hsep h⟩
    have ht := hmax _ hh
    rw [card_insert_of_notMem hn] at ht
    omega
  refine ⟨U,hu,hsep,?_⟩
  have hs : bad π L ⊆ U.biUnion (fun q => (univ : Finset E) ×ˢ ball π R q.2) := by
    intro p hp
    obtain ⟨q,hq,he⟩ := hnear p hp
    exact mem_biUnion.mpr ⟨q,hq,mem_product.mpr ⟨mem_univ _,(mem_ball _ _ _ _).mpr he⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simp only [card_product,card_univ]
  refine (sum_le_sum fun q _ => Nat.mul_le_mul_left (Fintype.card E)
    (ball_card π q.2 R)).trans ?_
  simp [sizeW]

end Path
end HKV
