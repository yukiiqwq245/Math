import Schrijver.Toggle

/-! # Incidence sets and parity -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {X Y : Row V} {m : Sys V} {T U : Finset (V × V)} {i j : V}

def bits (X : Row V) := univ.filter (fun x : V × V => x.2 ∈ X x.1)
def rows (T : Finset (V × V)) := fun i => univ.filter (fun j => (i,j) ∈ T)

@[simp] theorem mem_bits : (i,j) ∈ bits X ↔ j ∈ X i := by simp [bits]
@[simp] theorem mem_rows : j ∈ rows T i ↔ (i,j) ∈ T := by simp [rows]

@[simp] theorem bits_rows (T : Finset (V × V)) : bits (rows T) = T := by
  ext ⟨i,j⟩; simp

@[simp] theorem rows_bits (X : Row V) : rows (bits X) = X := by
  ext i j; simp

theorem row_count (T : Finset (V × V)) (i : V) :
    (T.filter (fun x => x.1 = i)).card = (rows T i).card := by
  refine card_bij' (fun x _ => x.2) (fun j _ => (i,j)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    change a = i at e
    subst a
    exact mem_rows.mpr h
  · intro j h
    exact mem_filter.mpr ⟨mem_rows.mp h,rfl⟩
  · rintro ⟨a,b⟩ h
    exact Prod.ext (mem_filter.mp h).2.symm rfl
  · intro _ _; rfl

theorem row_size {T : Finset (V × V)} (hi : Set.InjOn Prod.fst (↑T : Set (V × V))) (i : V) :
    (rows T i).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact congrArg Prod.snd (hi (mem_rows.mp ha) (mem_rows.mp hb) rfl)

theorem bits_sub : bits X ⊆ bits Y ↔ ∀ i, X i ⊆ Y i := by
  constructor
  · intro h i j hj
    exact mem_bits.mp (h (mem_bits.mpr hj))
  · rintro h ⟨i,j⟩ hj
    exact mem_bits.mpr (h _ (mem_bits.mp hj))

theorem subset_flags (h : ∀ i, X i ⊆ nbr G i) : bits X ⊆ flags G := by
  rintro ⟨i,j⟩ h1
  exact mem_flags.mpr (mem_nbr.mp (h _ (mem_bits.mp h1)))

theorem accepts_stable : accepts X m ↔ Stable (localPair m) (bits X) := by
  constructor
  · rintro h ⟨i,j⟩
    exact mem_bits.trans ((h i j).trans mem_bits.symm)
  · intro h i j
    exact mem_bits.symm.trans ((h (i,j)).trans mem_bits)

theorem Allowed.even (h : Allowed G S X) : Even (bits X).card := by
  apply stable_even (by_reverse G) (subset_flags h.sub_nbr)
  rintro ⟨i,j⟩
  by_cases he : G.Adj i j
  · simpa only [reverse,if_pos he,Prod.swap_prod_mk,mem_bits] using (h.sym j i)
  · simp [reverse,he]

theorem Allowed.diff (hx : Allowed G S X) (hy : Allowed G S Y) :
    Allowed G S (fun i => X i \ Y i) := by
  refine ⟨fun i => sdiff_subset.trans (hx.sub i),?_⟩
  intro i j
  simp only [mem_sdiff,hx.sym i j,hy.sym i j]

theorem Allowed.toggle (hx : Allowed G S X) (hy : Allowed G S Y) :
    Allowed G S (Loop.toggle X Y) := by
  constructor
  · intro i j hj
    rw [Loop.toggle,mem_symmDiff] at hj
    exact hj.elim (fun h => hy.sub i h.1) (fun h => hx.sub i h.1)
  · intro i j
    simp only [Loop.toggle,mem_symmDiff,hx.sym i j,hy.sym i j]

end Schrijver.Loop
