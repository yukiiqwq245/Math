import Schrijver.Directed

/-! # A bijection from invariant edge subsets to compatible orientations -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : Sys V} {X Y : Row V}

def toggle (X Y : Row V) := fun i => symmDiff (Y i) (X i)

omit [Fintype V] in
theorem toggle_twice (X Y : Row V) : toggle X (toggle X Y) = Y := by
  funext i
  exact symmDiff_symmDiff_cancel_right _ _

theorem toggle_sub (hx : ∀ i, X i ⊆ nbr G i) (hy : ∀ i, Y i ⊆ nbr G i) (i : V) :
    toggle X Y i ⊆ nbr G i := by
  intro j h
  rw [toggle,mem_symmDiff] at h
  exact h.elim (fun h => hy i h.1) (fun h => hx i h.1)

theorem to_works (hx : X ∈ compatible G m) (hy : Y ∈ compatible G m) :
    toggle X Y ∈ works G univ m := by
  obtain ⟨hx,hp⟩ := mem_compatible.mp hx
  obtain ⟨hy,hq⟩ := mem_compatible.mp hy
  have hs := toggle_sub hx.sub hy.sub
  refine mem_works.mpr ⟨⟨?_,?_⟩,?_⟩
  · simpa only [near_univ] using hs
  · intro i j
    by_cases h : G.Adj i j
    · rw [toggle,toggle,mem_symmDiff,mem_symmDiff,hy.reverse h,hx.reverse h]
      tauto
    · have h1 : j ∉ toggle X Y i := fun h' => h (mem_nbr.mp (hs i h'))
      have h2 : i ∉ toggle X Y j := fun h' => h (mem_nbr.mp (hs j h')).symm
      exact iff_of_false h1 h2
  · intro i j
    by_cases hj : j ∈ nbr G i
    · rw [toggle,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,(hq i).flip j hj]
      tauto
    · rw [(hp i).fixes hj]

theorem to_compatible (hx : X ∈ compatible G m) (hy : Y ∈ works G univ m) :
    toggle X Y ∈ compatible G m := by
  obtain ⟨hx,hp⟩ := mem_compatible.mp hx
  obtain ⟨hy,hq⟩ := mem_works.mp hy
  have hs := toggle_sub hx.sub hy.sub_nbr
  have h (i j : V) (he : G.Adj i j) :
      j ∈ toggle X Y i ↔ i ∉ toggle X Y j := by
    rw [toggle,toggle,mem_symmDiff,mem_symmDiff,hx.reverse he,hy.sym i j]
    tauto
  refine mem_compatible.mpr ⟨⟨?_,?_⟩,?_⟩
  · intro i j
    refine ⟨fun he => ?_,fun h' => h'.elim (fun a => mem_nbr.mp (hs i a))
      (fun a => (mem_nbr.mp (hs j a)).symm)⟩
    exact or_iff_not_imp_left.mpr (fun hn => (h j i he.symm).mpr hn)
  · intro i j hj
    exact (h i j (mem_nbr.mp (hs i hj))).mp hj
  · intro i
    refine ⟨(hp i).toPairs,fun j hj => ?_⟩
    rw [toggle,mem_symmDiff,mem_symmDiff,(hp i).flip j hj,hq i j]
    tauto

theorem directions_eq (hm : m ∈ systems G) :
    (works G univ m).card = (compatible G m).card := by
  obtain ⟨X,hx⟩ := exists_direction hm
  exact card_bij' (fun Y _ => toggle X Y) (fun Y _ => toggle X Y)
    (fun _ hy => to_compatible hx hy) (fun _ hy => to_works hx hy)
    (fun _ _ => toggle_twice _ _) (fun _ _ => toggle_twice _ _)

end Schrijver.Loop
