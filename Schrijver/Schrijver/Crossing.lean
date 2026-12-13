import Schrijver.HalfNorm
import Schrijver.PairCauchy

/-! # Fibrewise counting after the crossing labels have been specified -/
noncomputable section
namespace Schrijver.Closure
open Real Finset Port Network Cutset
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {H T K D : Finset A}
  {p : A → A} {b : V → ℕ} {i j : V} {a : A}
open Network


variable {E : Finset A} {f : V → Finset A → ℝ}

def crossing (g : A → V) (p : A → A) (H : Finset A) :=
  H.filter fun a => g a ≠ g (p a)

omit [Fintype V] in
theorem cross_mem : a ∈ crossing g p H ↔ a ∈ H ∧ g a ≠ g (p a) := by simp [crossing]

omit [Fintype V] in
theorem cross_paired (hp : Pairs H p) (g : A → V) : Paired p (crossing g p H) := by
  refine ⟨hp.inv,fun a => ?_,fun a ha => (hp.move _).mpr (cross_mem.mp ha).1⟩
  rw [cross_mem,cross_mem,hp.stable,hp.inv,ne_comm]

omit [Fintype V] in
theorem cross_row (hp : Pairs H p) (g : A → V) (i : V) :
    atRow g (crossing g p H) i = loose p (atRow g H i) := by
  ext a
  rw [Network.mem_row,cross_mem,loose,mem_filter,Network.mem_row,Network.mem_row,hp.stable]
  by_cases ht : g a = i
  · rw [ht,ne_comm]; tauto
  · tauto

def closed (g : A → V) (H : Finset A) (b : V → ℕ) (p : A → A) :=
  (targets g H b).filter (Stable p)

theorem closed_mem : K ∈ closed g H b p ↔ (K ⊆ H ∧ ∀ i, occ g K i = b i) ∧ Stable p K := by
  simp only [closed,mem_filter,target_mem]

theorem project_closed (hp : Pairs H p) (hk : K ∈ closed g H b p) :
    K ∩ crossing g p H ∈ classes (crossing g p H) p :=
  mem_classes.mpr ⟨inter_subset_right,(closed_mem.mp hk).2.inter (cross_paired hp g).closed⟩

theorem local_closed (hp : Pairs H p) (hk : K ∈ closed g H b p) (i : V) :
    atRow g K i ∈ admissible p (atRow g H i) (b i) (atRow g (K ∩ crossing g p H) i) := by
  obtain ⟨⟨hs,hb⟩,hd⟩ := closed_mem.mp hk
  refine adm_mem.mpr ⟨⟨filter_subset_filter _ hs,hb i⟩,?_,?_⟩
  · intro a ha hc
    simp only [Network.mem_row,(Network.mem_row.mp ha).2,(Network.mem_row.mp hc).2,hd a]
  · intro a ha hc
    obtain ⟨ha,hi⟩ := Network.mem_row.mp ha
    have he : a ∈ crossing g p H := cross_mem.mpr
      ⟨ha,fun h => hc (Network.mem_row.mpr ⟨hp.member ha,h.symm.trans hi⟩)⟩
    simp only [Network.mem_row,mem_inter,he,and_true]

theorem closed_fibres (hp : Pairs H p) (g : A → V) (b : V → ℕ) :
    ((closed g H b p).card:ℝ) ≤
      ∑ D ∈ classes (crossing g p H) p, ∏ i, val p (atRow g H i) (b i) (atRow g D i) := by
  have hc := card_eq_sum_card_fiberwise (s:=closed g H b p)
    (t:=classes (crossing g p H) p) (f:=fun K => K ∩ crossing g p H)
    (fun _ hk => project_closed hp hk)
  rw [hc,Nat.cast_sum]
  apply sum_le_sum
  intro D _
  let r := fun i => admissible p (atRow g H i) (b i) (atRow g D i)
  have hu : ∏ i, val p (atRow g H i) (b i) (atRow g D i) =
      ((Fintype.piFinset r).card:ℝ) := by rw [Fintype.card_piFinset,Nat.cast_prod]; rfl
  rw [hu,Nat.cast_le]
  apply card_le_card_of_injOn (atRow g)
  · intro K h
    obtain ⟨hK,rfl⟩ := mem_filter.mp h
    exact Fintype.mem_piFinset.mpr (local_closed hp hK)
  · exact fun _ _ _ _ he => same_rows (congrFun he)

end Schrijver.Closure
