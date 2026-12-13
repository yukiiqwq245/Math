import Schrijver.ReachBound
import Schrijver.FillOne

/-! # The price of any number of new pairs with a given number of loops -/
noncomputable section
namespace Schrijver.Network
open Real Finset Port
open scoped Classical

variable {V A : Type} [Fintype V] {g : A → V} {E T R J : Finset A}
  {c : V → ℕ} {i j u : V} {p : A → A} {b : A} {l z : ℕ}


variable {W : Finset V}

def totalRate (g : A → V) (p : A → A) (J : Finset A) (l z : ℕ) :=
  (∑ b ∈ J, rate l z (g b) (g (p b)))/2

def loopEnds (g : A → V) (p : A → A) (J : Finset A) :=
  J.filter fun b => g b = g (p b)

omit [Fintype V] in
theorem rate_symm (l z : ℕ) (i j : V) : rate l z i j = rate l z j i := by
  simp only [rate,eq_comm]

omit [Fintype V] in
theorem totalRate_eq (g : A → V) (p : A → A) (J : Finset A) (l z : ℕ) :
    totalRate g p J l z =
    J.card * capLink l z / 2 + (loopEnds g p J).card * (capLoop l-capLink l z) / 2 := by
  have he : ∑ b ∈ J, rate l z (g b) (g (p b)) =
      (∑ _ ∈ J, capLink l z) + ∑ _ ∈ loopEnds g p J, (capLoop l-capLink l z) := by
    rw [loopEnds,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold rate
    split <;> ring
  rw [totalRate,he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

omit [Fintype V] in
theorem reduce_rate (g : A → V) (l z : ℕ) (hp : Paired p J) (hb : b ∈ J) :
    totalRate g p J l z = rate l z (g b) (g (p b)) + totalRate g p (rest p J b) l z := by
  have hs := sum_sdiff (hp.part hb) (f:=fun b => rate l z (g b) (g (p b)))
  rw [pair,sum_insert (by simpa using (hp.ne _ hb).symm),sum_singleton,hp.inv,
    rate_symm l z (g (p b))] at hs
  rw [totalRate,totalRate,rest,pair]
  linarith only [hs]

theorem Filling.bound (h : Filling g c p E J W l z) (hl : 1 ≤ l) :
    mass g c p (E ∪ J) ≤ exp (totalRate g p J l z) * mass g c p E := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · simp [totalRate]
    have hx : rest p J b ⊂ J :=
      ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs hb)).2 (by simp [pair])⟩
    have hh := rejoin hl h.toPaired (mem_union_right E hb) (h.before hb)
    rw [h.cut hb] at hh
    rw [reduce_rate g l z h.parts hb,exp_add,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (ih _ hx (h.step hb)) (exp_pos _).le)

end Schrijver.Network
