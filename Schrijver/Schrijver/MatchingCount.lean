import Schrijver.Mate

/-! # Counting perfect pairings with prescribed invariant subsets -/
noncomputable section
namespace Schrijver.Port
open Real Finset
open scoped Classical

def count : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1)*count n

@[simp] theorem count_zero : count 0 = 1 := rfl
@[simp] theorem count_one : count 1 = 0 := rfl
theorem count_step (n : ℕ) : count (n+2) = (n+1)*count n := rfl

theorem count_even (n : ℕ) : 0 < count (n+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+(n+1)=n+n+2 by omega,count_step]
    exact Nat.mul_pos (by omega) ih

theorem count_odd (n : ℕ) : count (n+n+1) = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+(n+1)+1=n+n+1+2 by omega,count_step,ih,mul_zero]

theorem count_pos {d : ℕ} : 0 < count d ↔ Even d := by
  constructor
  · intro h
    by_cases he : d = d/2+d/2
    · exact ⟨d/2,he⟩
    rw [show d=d/2+d/2+1 by omega,count_odd] at h
    omega
  · rintro ⟨k,rfl⟩
    exact count_even k

variable {V : Type} [Fintype V] {S T : Finset V}

theorem card_zero : (all (∅ : Finset V)).card = 1 := by
  rw [card_eq_one]
  refine ⟨id,?_⟩
  ext p
  rw [mem_all,mem_singleton]
  constructor
  · intro h
    funext i
    exact h.fixes (by simp)
  · rintro rfl
    exact ⟨fun _ => rfl,fun _ => by simp⟩

theorem all_card (S : Finset V) : (all S).card = count S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · rw [card_zero,card_empty,count_zero]
    have hi' : 0 < S.card := card_pos.mpr ⟨i,hi⟩
    have hh := sum_fiberwise_of_maps_to (s:=all S) (t:=S.erase i) (g:=fun p => p i)
      (fun p hp => (mem_all.mp hp).other hi) (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
    rw [← hh]
    calc
      _ = ∑ _j ∈ S.erase i, count (S.card-2) := by
        refine sum_congr rfl (fun j hj => ?_)
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        have hs : ({i,j} : Finset V) ⊆ S := by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl <;> assumption
        have hlt : S \ {i,j} ⊂ S :=
          ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 (by simp)⟩
        rw [mate_card hi hj hne.symm,ih _ hlt,card_sdiff_of_subset hs,card_pair hne.symm]
      _ = count S.card := by
        rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hi]
        generalize S.card = n at hi' ⊢
        rcases n with _|(_|m)
        · omega
        · simp
        · rfl

theorem keep_count (hs : T ⊆ S) :
    (keep S T).card = count T.card*count (S.card-T.card) := by
  rw [keep_card hs,all_card,all_card,card_sdiff_of_subset hs]

theorem stable_even {p : V → V} (hp : Pairs S p) (hs : T ⊆ S) (he : Stable p T) :
    Even T.card := by
  have hh : 0 < (all T).card := card_pos.mpr ⟨_,mem_all.mpr (hp.restrict hs he)⟩
  rwa [all_card,count_pos] at hh

end Schrijver.Port
