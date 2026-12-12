import HKV28.Conditional
import HKV28.Exchange

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

open HKV.Types HKV.Path
namespace Calib
variable {E A S : Type} [Fintype E] [Fintype A] [Fintype S]
    [DecidableEq E] [DecidableEq A] [DecidableEq S] {G : Net E A} (c : Calib G)

/-! A counting version of the switching argument, inside a fixed type. -/
variable {k L : ℕ} (a : S → A) (p : Port E S) (w : Word E)

def choices (π : Wiring E S) :=
  if witness π p w then
    (univ.filter (fun y => a y = a p.2)) \ (used π p.2 w).image Prod.snd
  else ∅

omit [Fintype E] [Fintype A] in
lemma choice_info (π : Wiring E S) {y : S} (hy : y ∈ choices a p w π) :
    witness π p w ∧ a y = a p.2 ∧ (p.1,y) ∉ used π p.2 w := by
  by_cases hw : witness π p w
  · rw [choices,if_pos hw,Finset.mem_sdiff,mem_filter] at hy
    exact ⟨hw,hy.1.2,fun h => hy.2 (mem_image_of_mem _ h)⟩
  · simp [choices,hw] at hy

lemma choice_count (π : Wiring E S) (ha : hist a = c.countA k) (hw : w.length ≤ L) :
    (if witness π p w then k-L else 0) ≤ (choices a p w π).card := by
  unfold choices
  split
  · have hh := c.many_same ha p.2
    have ht : ((used π p.2 w).image Prod.snd).card ≤ L :=
      card_image_le.trans ((used_size _ _ _).trans hw)
    exact (tsub_le_tsub hh ht).trans (le_card_sdiff _ _)
  · exact Nat.zero_le _

abbrev Domain (G : Net E A) (a : S → A) (p : Port E S) (w : Word E) :=
  Σ π : Fitted G a, ↥(choices a p w π.val)

def swapMap (G : Net E A) : Domain G a p w → Fitted G a :=
  fun x => ⟨Path.exchange x.1.val p x.2.val, exchange_fit _ _ _ G a x.1.property
    (choice_info _ _ _ _ x.2.property).2.1⟩

lemma decode (G : Net E A) (x : Domain G a p w) :
    recover (swapMap a p w G x).val p w = x.2.val := by
  obtain ⟨hw,_,hu⟩ := choice_info _ _ _ _ x.2.property
  exact exchange_recover _ _ _ _ hw hu

lemma swap_inj (G : Net E A) : Function.Injective (swapMap a p w G) := by
  intro x y h
  have hb : x.2.val = y.2.val := by rw [← decode _ _ _ _ x,← decode _ _ _ _ y,h]
  have hp : x.1 = y.1 := by
    apply Subtype.ext
    calc
      x.1.val = Path.exchange (swapMap a p w G x).val p x.2.val := (exchange_twice _ _ _).symm
      _ = Path.exchange (swapMap a p w G y).val p y.2.val := by rw [h,hb]
      _ = y.1.val := exchange_twice _ _ _
  cases x; cases y
  simp only at hp hb
  subst_vars
  exact congrArg _ (Subtype.ext hb)

lemma sum_witness (ha : hist a = c.countA k) (hw : w.length ≤ L) :
    (∑ π : Fitted G a, if witness π.val p w then k-L else 0) ≤ Fintype.card (Fitted G a) := by
  have hh := Fintype.card_le_of_injective _ (swap_inj a p w G)
  unfold Domain at hh
  rw [Fintype.card_sigma] at hh
  simp only [Fintype.card_coe] at hh
  exact (sum_le_sum fun π _ => c.choice_count a p w π.val ha hw).trans hh

lemma sum_bad_single (ha : hist a = c.countA k) (L : ℕ) :
    (∑ π : Fitted G a, if p ∈ bad π.val L then k-L else 0) ≤
      sizeW E L * Fintype.card (Fitted G a) := by
  calc
    _ ≤ ∑ π : Fitted G a, ∑ v ∈ words L, if witness π.val p v then k-L else 0 := by
      apply sum_le_sum
      intro π _
      split
      · next hp =>
        obtain ⟨v,hl,h1,h2⟩ := (mem_bad _ _ _).mp hp
        have hh : witness π.val p v := ⟨h1,h2⟩
        refine le_trans ?_ (single_le_sum (fun i _ => Nat.zero_le _) ((mem_words v L).mpr hl))
        rw [if_pos hh]
      · exact Nat.zero_le _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine (sum_le_sum fun v hv => c.sum_witness a p v ha ((mem_words _ _).mp hv)).trans ?_
      simp [sizeW]

theorem short_bound (ha : hist a = c.countA k) (L : ℕ) :
    (∑ π : Fitted G a, (bad π.val L).card * (k-L)) ≤
      Fintype.card E * Fintype.card S * (sizeW E L * Fintype.card (Fitted G a)) := by
  have hh := sum_le_sum (s:=univ) (fun p _ => c.sum_bad_single a p ha L)
  rw [Finset.sum_comm] at hh
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,smul_eq_mul,
    Fintype.card_prod] at hh
  exact hh

end Calib
end HKV
