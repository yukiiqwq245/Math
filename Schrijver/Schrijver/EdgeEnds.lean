import Schrijver.Character
import Schrijver.Mu

/-! # Paired incidences for graphs with loops and repeated edges -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


def atRow (g : A → V) (T : Finset A) (i : V) := T.filter fun a => g a = i
def occ (g : A → V) (T : Finset A) (i : V) := (atRow g T i).card
def unitAt (i u : V) : ℕ := if i = u then 1 else 0
def marks (i j u : V) := unitAt i u + unitAt j u
def reduce (c : V → ℕ) (i u : V) := c u - 2 * unitAt i u

/-- Unions of active pairs can be restricted without modifying the pairing. -/
structure Paired (p : A → A) (E : Finset A) : Prop where
  inv : Function.Involutive p
  closed : Stable p E
  ne : ∀ b ∈ E, p b ≠ b

omit [Fintype V] in
@[simp] theorem mem_row : b ∈ atRow g T i ↔ b ∈ T ∧ g b = i := by simp [atRow]

omit [Fintype V] in
@[simp] theorem unit_same (i : V) : unitAt i i = 1 := if_pos rfl

omit [Fintype V] in
theorem unit_ne (h : i ≠ u) : unitAt i u = 0 := if_neg h

omit [Fintype V] in
theorem occ_mono (g : A → V) (h : T ⊆ E) (i : V) : occ g T i ≤ occ g E i :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype V] in
theorem occ_union (g : A → V) (h : Disjoint T R) (i : V) :
    occ g (T ∪ R) i = occ g T i + occ g R i := by
  rw [occ,atRow,filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

omit [Fintype V] in
theorem occ_insert (g : A → V) (h : b ∉ T) (i : V) :
    occ g (insert b T) i = occ g T i + unitAt (g b) i := by
  simp only [occ,atRow,filter_insert,unitAt]
  split
  · rw [card_insert_of_notMem (by simp [h])]
  · simp

def pair (p : A → A) (b : A) := ({b,p b} : Finset A)
def rest (p : A → A) (E : Finset A) (b : A) := E \ pair p b

namespace Paired
variable (h : Paired p E)
include h

theorem part (hb : b ∈ E) : pair p b ⊆ E :=
  insert_subset hb (singleton_subset_iff.mpr ((h.closed _).mpr hb))

theorem stable_pair (b : A) : Stable p (pair p b) := by
  intro a
  have hh : p a = b ↔ a = p b :=
    ⟨fun he => (h.inv a).symm.trans (congrArg p he),fun he => he ▸ h.inv b⟩
  simp only [pair,mem_insert,mem_singleton,hh,h.inv.injective.eq_iff,or_comm]

theorem smaller (b : A) : Paired p (rest p E b) :=
  ⟨h.inv,h.closed.diff (h.stable_pair b),fun _ ha => h.ne _ (mem_sdiff.mp ha).1⟩

omit [Fintype V] in
theorem occ_pair (hb : b ∈ E) (g : A → V) (i : V) :
    occ g (pair p b) i = marks (g b) (g (p b)) i := by
  rw [pair,occ_insert _ (by simpa using (h.ne _ hb).symm),marks,add_comm]
  simp [occ,atRow,unitAt,filter_singleton]
  split <;> simp

omit [Fintype V] in
theorem subtract (hb : b ∈ E) (g : A → V) (i : V) :
    occ g (rest p E b) i + marks (g b) (g (p b)) i = occ g E i := by
  rw [← h.occ_pair hb,rest,← occ_union _ sdiff_disjoint,sdiff_union_of_subset (h.part hb)]

end Paired

def wt (c r : V → ℕ) := ∏ i, mu (c i) (r i)
def mass (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A) :=
  ∑ T ∈ classes E p, wt c (occ g T)
def source (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A) (i j : V) :=
  ∑ T ∈ classes E p, wt c (occ g T + marks i j)

theorem wt_nn (c r : V → ℕ) : 0 ≤ wt c r := prod_nonneg fun _ _ => mu_nn _ _

theorem mass_nn (g : A → V) (c : V → ℕ) (p : A → A) (E : Finset A) :
    0 ≤ mass g c p E := sum_nonneg fun _ _ => wt_nn _ _

theorem mass_mono (g : A → V) (c : V → ℕ) (p : A → A) (h : T ⊆ E) :
    mass g c p T ≤ mass g c p E := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => wt_nn _ _)
  exact fun X hx => mem_classes.mpr ⟨(mem_classes.mp hx).1.trans h,(mem_classes.mp hx).2⟩

end Schrijver.Network
