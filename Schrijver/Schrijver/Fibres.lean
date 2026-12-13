import Schrijver.Feasible

/-! # The exact number of completions of each feasible terminal selection -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
  {X Y : Row V} {T U : Finset (V × V)} {m : Sys V}

theorem toggle_bits (X Y : Row V) :
    bits (toggle X Y) = symmDiff (bits Y) (bits X) := by
  ext ⟨i,j⟩
  simp only [mem_bits,toggle,mem_symmDiff]

theorem stable_symm {L : Type} [DecidableEq L] {A B : Finset L} {p : L → L}
    (ha : Stable p A) (hb : Stable p B) : Stable p (symmDiff A B) := by
  intro x
  simp only [mem_symmDiff,ha x,hb x]

theorem toggle_compl (ht : T ∈ terms G S v)
    (hx : X ∈ completions G S v m T) (hy : Y ∈ completions G S v m T) :
    toggle X Y ∈ works G (S.erase v) m := by
  obtain ⟨hx,hp⟩ := mem_completions.mp hx
  obtain ⟨hy,hq⟩ := mem_completions.mp hy
  refine mem_works.mpr ⟨hx.toggle hy,accepts_stable.mpr ?_⟩
  have ha : bits (toggle X Y) = symmDiff (bits Y ∪ T) (bits X ∪ T) := by
    rw [toggle_bits]
    ext i
    have h1 : i ∈ bits X → i ∉ T := fun h => disjoint_left.mp (fresh hx (mem_terms.mp ht).1) h
    have h2 : i ∈ bits Y → i ∉ T := fun h => disjoint_left.mp (fresh hy (mem_terms.mp ht).1) h
    simp only [mem_symmDiff,mem_union]
    tauto
  rw [ha]
  exact stable_symm hq hp

theorem toggle_work (ht : T ∈ terms G S v)
    (hx : X ∈ completions G S v m T) (hy : Y ∈ works G (S.erase v) m) :
    toggle X Y ∈ completions G S v m T := by
  obtain ⟨hx,hp⟩ := mem_completions.mp hx
  obtain ⟨hy,hq⟩ := mem_works.mp hy
  refine mem_completions.mpr ⟨hx.toggle hy,?_⟩
  have ha : bits (toggle X Y) ∪ T = symmDiff (bits Y) (bits X ∪ T) := by
    rw [toggle_bits]
    ext i
    have h2 : i ∈ bits Y → i ∉ T := fun h => disjoint_left.mp (fresh hy (mem_terms.mp ht).1) h
    simp only [mem_symmDiff,mem_union]
    tauto
  rw [ha]
  exact stable_symm (accepts_stable.mp hq) hp

theorem equal_fibres (ht : T ∈ feasible G S v m) :
    ((completions G S v m T).card:ℝ) = ways G (S.erase v) m := by
  obtain ⟨ht,⟨X,hx⟩⟩ := mem_feasible.mp ht
  have he : (completions G S v m T).card = (works G (S.erase v) m).card :=
    card_bij' (fun Y _ => toggle X Y) (fun Y _ => toggle X Y)
      (fun _ hy => toggle_compl ht hx hy) (fun _ hy => toggle_work ht hx hy)
      (fun _ _ => toggle_twice _ _) (fun _ _ => toggle_twice _ _)
  rw [he,ways]

end Schrijver.Loop
