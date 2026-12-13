import Schrijver.CircleTriangleBound

/-! # Deleting a triangle through the anchor -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


variable {a b k l u z : V}

def remain (S : Finset V) (i j k : V) := ((S.erase i).erase j).erase k

omit [Fintype V] in
theorem mem_remain : l ∈ remain S i j k ↔ l ∈ S ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  simp only [remain,mem_erase]
  tauto

theorem web_triple {p : V × V} (hw : p ∈ web (S.erase i)) :
    TripleAway (remain S i p.1 p.2) i p.1 p.2 := by
  obtain ⟨a,b,c⟩ := distinct_web hw
  exact ⟨by simp [mem_remain],by simp [mem_remain],by simp [mem_remain],a,b,c⟩

theorem web_restore {p : V × V} (hi : i ∈ S) (hw : p ∈ web (S.erase i)) :
    insert i (insert p.1 (insert p.2 (remain S i p.1 p.2))) = S := by
  obtain ⟨ha,hb,hc⟩ := mem_web hw
  rw [remain,insert_erase (mem_erase.mpr ⟨hc.symm,hb⟩),insert_erase ha,insert_erase hi]

theorem remain_card {p : V × V} (hi : i ∈ S) (hw : p ∈ web (S.erase i)) :
    (remain S i p.1 p.2).card + 3 = S.card := by
  have h := web_triple hw
  have h1 : p.1 ∉ insert p.2 (remain S i p.1 p.2) := by simp [h.jk,h.fj]
  have h2 : i ∉ insert p.1 (insert p.2 (remain S i p.1 p.2)) := by simp [h.ij,h.ik,h.fi]
  have hh := congrArg Finset.card (web_restore hi hw)
  rwa [card_insert_of_notMem h2,card_insert_of_notMem h1,card_insert_of_notMem h.fk] at hh

theorem remaining_bound {p : V × V} (hi : i ∈ S) (hw : p ∈ web (S.erase i))
    (ht : T ⊆ remain S i p.1 p.2) (hp : 0 < T.card) (hc : ∀ l ∈ T, Common G i p.1 p.2 l) :
    part G S i p.1 p.2 ≤ I G (remain S i p.1 p.2) * tripleRate G T.card i p.1 p.2 := by
  have hh := triangle_bound (web_triple hw) ht hp hc
  rwa [web_restore hi hw] at hh

omit [Fintype V] in
theorem common_top (h : TripleAway S i j k) (hl : l ∈ S) :
    Common ⊤ i j k l :=
  ⟨(ne_of_mem_of_not_mem hl h.fi).symm,(ne_of_mem_of_not_mem hl h.fj).symm,
    (ne_of_mem_of_not_mem hl h.fk).symm⟩

def basicRate (m : ℕ) :=
  (1/2:ℝ)^m * Angle.H m ^ 2 * ((3/2) * (2/π) * (1/((m:ℝ)*(m+1))))

omit [Fintype V] in
theorem rate_top (m : ℕ) (h : TripleAway S i j k) :
    tripleRate ⊤ m i j k = basicRate m := by
  simp only [tripleRate,rate,corner,SimpleGraph.top_adj,ne_eq,h.ij,h.jk,h.ik,h.ij.symm,
    h.jk.symm,h.ik.symm,not_false_eq_true,true_and,if_true,gapCost,basicRate]
  ring

theorem basic_nn (m : ℕ) : 0 ≤ basicRate m := by unfold basicRate; positivity

end Schrijver.Circular
