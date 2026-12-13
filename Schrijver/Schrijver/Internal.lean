import Schrijver.Bits
import Schrijver.Reciprocity
import Schrijver.ClassSize

/-! # The pairing on flags of active edges -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T U B W : Finset V}
  {X Y : Row V} {m : Sys V} {i j : V} {d : ℕ}

def inside (G : SimpleGraph V) (S : Finset V) : Finset (V × V) := bits (near G S)
def swapInside (G : SimpleGraph V) (S : Finset V) :=
  Port.cut (inside G S) (reverse G)

@[simp] theorem mem_inside : (i,j) ∈ inside G S ↔ j ∈ near G S i := mem_bits

theorem inside_sub (G : SimpleGraph V) (S : Finset V) :
    inside G S ⊆ flags G := subset_flags (near_sub G S)

theorem swap_inside (h : j ∈ near G S i) :
    swapInside G S (i,j) = (j,i) := by
  simp [swapInside,Port.cut,h,reverse,(mem_near.mp h).2.2]

theorem by_swap (G : SimpleGraph V) (S : Finset V) :
    Pairs (inside G S) (swapInside G S) := by
  apply (by_reverse G).restrict (inside_sub G S)
  rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  · simp only [reverse,if_pos h,Prod.swap_prod_mk,mem_inside]
    exact near_sym
  · simp [reverse,h]

theorem stable_inside : Stable (swapInside G S) (bits X) ↔
    ∀ i j, j ∈ near G S i → (j ∈ X i ↔ i ∈ X j) := by
  constructor
  · intro h i j e
    have hh := h (i,j)
    rw [swap_inside e,mem_bits,mem_bits] at hh
    exact hh.symm
  · rintro h ⟨i,j⟩
    by_cases e : j ∈ near G S i
    · rw [swap_inside e,mem_bits,mem_bits]
      exact (h i j e).symm
    · rw [(by_swap G S).fixes (mt mem_inside.mp e)]

theorem code_bits : bits X ∈ classes (inside G S) (swapInside G S) ↔ Allowed G S X := by
  rw [mem_classes,stable_inside,inside,bits_sub]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun i j => ?_⟩
    by_cases e : j ∈ near G S i
    · exact k _ _ e
    exact iff_of_false (fun hv => e (h i hv)) (fun hb => e (near_sym.mp (h j hb)))
  · exact fun h => ⟨h.sub,fun i j _ => h.sym i j⟩

theorem dual_card (G : SimpleGraph V) (S : Finset V) (m : Sys V) :
    ((classes (inside G S) (swapInside G S)).filter (Stable (localPair m))).card =
       (works G S m).card := by
  symm
  refine card_bij' (fun X _ => bits X) (fun Y _ => rows Y) ?_ ?_
    (fun _ _ => rows_bits _) (fun _ _ => bits_rows _)
  · intro X hx
    rwa [mem_filter,code_bits,← accepts_stable,← mem_works]
  · intro Y hy
    rwa [mem_works,← code_bits,accepts_stable,bits_rows,← mem_filter]

end Schrijver.Loop
