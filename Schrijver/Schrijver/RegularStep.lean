import Schrijver.Descent

/-! # Strict descent on a connected noncomplete regular graph -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

open Scalar Schrijver.Angle

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {p : ℕ → ℝ} {v i u : V}

omit [Fintype V] in
theorem two_away (hc : ¬CliqueComponents G) :
    ∃ u v i, G.Adj u i ∧ G.Adj v i ∧ v ≠ u ∧ ¬G.Adj u v := by
  rw [clique_iff_two_step] at hc
  push Not at hc
  obtain ⟨u,i,v,a,b,c,d⟩ := hc
  exact ⟨u,v,i,a,b.symm,Ne.symm c,d⟩

omit [Fintype V] in
theorem propagate {s : V → Prop} (hc : G.Preconnected) (h : ClosedPart G s)
    (hv : s v) (i : V) : s i := by
  have hr := hc v i
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hv
  | tail _ a ih => exact h a ih

theorem frontier (hc : G.Preconnected) (hne : S ≠ univ) (hv : v ∈ S) (hf : Full G S v) :
    ∃ u ∈ S, Full G S u ∧ (opened G S u).Nonempty := by
  by_contra! h
  have hh : ClosedPart G (fun i => i ∈ S ∧ Full G S i) := by
    intro i j e hi
    have hm := adj_near hi.2 e
    exact ⟨(mem_near.mp hm).2.1,opened_else hm (by simp [h i hi.1 hi.2])⟩
  exact hne (eq_univ_iff_forall.mpr fun i => (propagate (v:=v) hc hh ⟨hv,hf⟩ i).1)

theorem regular_step {d : ℕ} (hc : G.Preconnected) (hnc : ¬CliqueComponents G)
    (he : EvenDegrees G) (hp : Above G p) (hd : 4 ≤ d) (hreg : ∀ i, deg G i = d)
    (S : Finset V) (hs : S.Nonempty) : Descends G p S := by
  by_cases hu : S = univ
  · subst S
    obtain ⟨a,b,i,e,f,ne,hn⟩ := two_away hnc
    have hm (w : V) : Clean G univ w := by
      intro j _
      exact ⟨full_univ _ _,by rw [hreg,hreg]⟩
    have hi : (near G univ a ∩ near G univ b).Nonempty :=
      ⟨i,mem_inter.mpr ⟨adj_near (full_univ _ _) e,adj_near (full_univ _ _) f⟩⟩
    exact descent_two (mem_univ a) (full_pair he hp (mem_univ a) (mem_univ b) ne
      (by simp [hn]) (full_univ _ _) (full_univ _ _) (by rwa [hreg]) (by rw [hreg,hreg])
      (hm a) (hm b) hi)
  obtain ⟨v,hv,hm⟩ := exists_max_image S (size G S) hs
  by_cases hf : Full G S v
  · obtain ⟨w,hw,hf',hn⟩ := frontier hc hu hv hf
    refine descent_one hw (full_with_open he hp hw hf' (by rwa [hreg]) hn
      (fun j _ _ => by rw [hreg,hreg]) ?_)
    intro i hi
    rw [hreg,← hreg i]
    exact open_lt (mem_opened.mp hi).2
  · exact descent_open he hp hv hf hm

theorem regular_slack {d : ℕ} (hc : G.Preconnected) (hnc : ¬CliqueComponents G)
    (he : EvenDegrees G) (hd : 4 ≤ d) (hreg : ∀ i, deg G i = d) :
    0 < slack G potential univ :=
  strict_descent he hnc (regular_step hc hnc he (proxy_above G) hd hreg)

end Schrijver.Loop
