import Schrijver.ThinBound

/-! # Counting possible orientations inside the outer row -/
noncomputable section
namespace Schrijver.Transfer
open Real Finset
open scoped Classical

open Loop Rows

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {u v i j x y : V}
  {X Y : Row V} {P : Duo V} {a b : ℕ} {r : V → ℕ}
variable {W B : Finset V} {s t : V → ℕ} {m : ℕ}
variable {S T U : Finset V} {d : ℕ}

theorem dir_toggle (hx : Directs G X) (hy : Directs G Y) :
    bits (toggle X Y) ∈ Port.classes (flags G) (reverse G) := by
  refine Port.mem_classes.mpr ⟨subset_flags (toggle_sub hx.sub hy.sub),?_⟩
  rintro ⟨i,j⟩
  by_cases h : G.Adj i j
  · simp only [reverse,if_pos h,Prod.swap_prod_mk,mem_bits,toggle,mem_symmDiff,
      hx.reverse h,hy.reverse h]
    tauto
  · simp [reverse,h]

theorem dir_card (G : SimpleGraph V) :
    (directed G).card ≤ 2^((flags G).card/2) := by
  rw [← (by_reverse G).class_size]
  rcases (directed G).eq_empty_or_nonempty with he|⟨X,hx⟩
  · simp [he]
  refine card_le_card_of_injOn (fun Y => bits (toggle X Y))
    (fun _ hy => dir_toggle (mem_directed.mp hx) (mem_directed.mp hy)) ?_
  intro Y _ Z _ he
  have hh := congrArg (fun A => toggle X (rows A)) he
  simpa only [rows_bits,toggle_twice] using hh

theorem dir_only (G : SimpleGraph V) (W : Finset V) :
    (directed (inducedOn G W)).card ≤ 2^(edges G W) := by
  rw [edges,← induced_flags]
  exact dir_card _

end Schrijver.Transfer
