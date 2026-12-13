import Schrijver.AllPairs
import Schrijver.RegularStep

/-! # The maximum vertices left after the local rules -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

def PeakAt (G : SimpleGraph V) (S : Finset V) (d : ℕ) (i : V) :=
  i ∈ S ∧ size G S i = d

structure Plateau (G : SimpleGraph V) (S : Finset V) (d : ℕ) : Prop where
  exists_peak : ∃ i, PeakAt G S d i
  bound : ∀ i ∈ S, size G S i ≤ d
  full : ∀ i, PeakAt G S d i → Full G S i
  clean : ∀ i, PeakAt G S d i → Clean G S i
  close : ∀ i j, PeakAt G S d i → PeakAt G S d j → i ≠ j →
    (near G S i ∩ near G S j).Nonempty → G.Adj i j

variable {d : ℕ}

theorem peak_deg (hf : Full G S v) (hv : PeakAt G S d v) : deg G v = d :=
  Eq.trans (Eq.symm hf) hv.2

theorem plateau (he : EvenDegrees G) (hp : Above G p) (hs : S.Nonempty)
    (hn : ¬Descends G p S) : ∃ d, Plateau G S d := by
  obtain ⟨w,hw,hm⟩ := exists_max_image S (size G S) hs
  let d := size G S w
  have hf (i : V) (hi : PeakAt G S d i) : Full G S i := by
    by_contra ho
    exact hn (descent_open he hp hi.1 ho (fun j hj => (hm j hj).trans_eq hi.2.symm))
  have hb (i : V) (hi : PeakAt G S d i) (j : V) (hj : j ∈ near G S i) :
      size G S j ≤ deg G i :=
    (hm j (mem_near.mp hj).2.1).trans_eq (peak_deg (hf i hi) hi).symm
  have hc (i : V) (hi : PeakAt G S d i) : Clean G S i := by
    have h1 (j) (hj : j ∈ near G S i) (h : Full G S j) : deg G j ≤ deg G i :=
      le_trans (le_of_eq (Eq.symm h)) (hb i hi j hj)
    intro j hj
    suffices h : Full G S j from ⟨h,h1 j hj h⟩
    by_contra ho
    apply hn
    refine descent_one hi.1 (all_open_rule he hp hi.1 (hf _ hi)
      ⟨j,mem_opened.mpr ⟨hj,ho⟩⟩ h1 ?_)
    intro k hk
    obtain ⟨hk',hn'⟩ := mem_opened.mp hk
    exact lt_of_le_of_ne (hb i hi k hk') (fun eq => hn' (hf k
      ⟨(mem_near.mp hk').2.1,eq.trans (peak_deg (hf i hi) hi)⟩))
  refine ⟨d,⟨w,hw,rfl⟩,hm,hf,hc,?_⟩
  intro i j hi hj e h
  by_contra ha
  exact hn (descent_two hi.1 (all_pair_rule he hp hi.1 hj.1 e.symm
    (fun x => ha (mem_near.mp x).2.2) (hf _ hi) (hf _ hj)
    ((peak_deg (hf _ hi) hi).trans (peak_deg (hf _ hj) hj).symm) (hc _ hi) (hc _ hj) h))

end Schrijver.Loop
