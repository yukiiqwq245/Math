import Schrijver.Terminals
import Schrijver.PatternBound

/-! # The feasible terminal sets form a difference-closed even family -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
  {X Y : Row V} {T U : Finset (V × V)} {m : Sys V}

def completions (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) (T : Finset (V × V)) :=
  (codes G (S.erase v)).filter fun Y => accepts (attached Y T) m

def feasible (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) :=
  (terms G S v).filter fun T => (completions G S v m T).Nonempty

@[simp] theorem mem_completions : Y ∈ completions G S v m T ↔
    Allowed G (S.erase v) Y ∧ Stable (localPair m) (bits Y ∪ T) := by
  simp only [completions,mem_filter,mem_codes,accepts_stable,attach_bits]

@[simp] theorem mem_feasible : T ∈ feasible G S v m ↔
    T ∈ terms G S v ∧ (completions G S v m T).Nonempty := by
  simp only [feasible,mem_filter]

theorem term_even (hm : m ∈ systems G) (ht : T ∈ feasible G S v m) : Even T.card := by
  obtain ⟨ht,⟨Y,hy⟩⟩ := mem_feasible.mp ht
  have hs := (mem_terms.mp ht).1
  obtain ⟨hy,h⟩ := mem_completions.mp hy
  have hb := subset_flags (attach_sub hy hs)
  rw [attach_bits] at hb
  have he := stable_even (by_local hm) hb h
  rw [card_union_of_disjoint (fresh hy hs)] at he
  obtain ⟨a,ha⟩ := hy.even
  obtain ⟨b,hb'⟩ := he
  exact ⟨b-a,by omega⟩

theorem term_diff (ht : T ∈ feasible G S v m) (hu : U ∈ feasible G S v m) :
    T \ U ∈ feasible G S v m := by
  obtain ⟨ht,⟨X,hx⟩⟩ := mem_feasible.mp ht
  obtain ⟨hu,⟨Y,hy⟩⟩ := mem_feasible.mp hu
  obtain ⟨ht,hi⟩ := mem_terms.mp ht
  obtain ⟨hu,_⟩ := mem_terms.mp hu
  obtain ⟨hx,hp⟩ := mem_completions.mp hx
  obtain ⟨hy,hq⟩ := mem_completions.mp hy
  refine mem_feasible.mpr ⟨mem_terms.mpr ⟨sdiff_subset.trans ht,
    fun _ ha _ hb => hi (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1⟩,?_⟩
  refine ⟨fun i => X i \ Y i,mem_completions.mpr ⟨hx.diff hy,?_⟩⟩
  have he : bits (fun i => X i \ Y i) ∪ (T \ U) = (bits X ∪ T) \ (bits Y ∪ U) := by
    ext ⟨i,j⟩
    have h1 : (i,j) ∈ bits X → (i,j) ∉ U := fun h => disjoint_left.mp (fresh hx hu) h
    have h2 : (i,j) ∈ bits Y → (i,j) ∉ T := fun h => disjoint_left.mp (fresh hy ht) h
    simp only [mem_bits,mem_sdiff,mem_union] at h1 h2 ⊢
    tauto
  rw [he]
  convert! hp.diff hq using 1
  ext x; simp only [mem_sdiff]

theorem valid (hm : m ∈ systems G) (S : Finset V) (v : V) :
    Patterns.Valid (feasible G S v m) Prod.fst :=
  ⟨fun _ ht => ⟨term_even hm ht,(mem_terms.mp (mem_feasible.mp ht).1).2⟩,
    fun _ ht _ hu => by
      convert! term_diff ht hu using 1
      ext x; simp only [mem_sdiff]⟩

end Schrijver.Loop
