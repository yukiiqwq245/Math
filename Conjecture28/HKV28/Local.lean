import HKV28.SchwarzIter
import HKV28.Region
import HKV28.Chart

open Finset Equiv
open scoped BigOperators Classical
noncomputable section
namespace HKV
set_option maxHeartbeats 600000

open Polynomial Filter Topology
open scoped ComplexConjugate

/-! Comparing the score at a port in two isomorphic finite neighborhoods. -/
variable {E S T : Type}

def Radial (π : Wiring E S) (r : S → ℕ) :=
  ∀ e u, r u ≤ r (π e u) + 1 ∧ r (π e u) ≤ r u + 1

lemma radial_level (π : Wiring E S) (L : ℕ) (x : S) : Radial π (Path.level π L x) :=
  fun e u => (Path.adjacent π L x u e).symm

abbrev Interior (r : S → ℕ) (R : ℕ) := {x : S // r x ≤ R}

structure Patch (π : Wiring E S) (σ : Wiring E T) (r : S → ℕ) (s : T → ℕ)
    (a : Port E S → ℝ) (b : Port E T → ℝ) (x : S) (y : T) (R : ℕ) where
  f : Interior r R → T
  inj : Function.Injective f
  ran : ∀ t, t ∈ Set.range f ↔ s t ≤ R
  lvl : ∀ i, s (f i) = r i.val
  same : ∀ e i, a (e,i.val) = b (e,f i)
  center : ∃ i, i.val = x ∧ f i = y
  nextP : ∀ e i, r i.val < R → ∃ j : Interior r R,
    π e i.val = j.val ∧ σ e (f i) = f j

lemma interior_range (r : S → ℕ) (R : ℕ) (x : S) :
    x ∈ Set.range (fun i : Interior r R => i.val) ↔ r x ≤ R := by
  exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩

lemma radial_boundary {π : Wiring E S} {r : S → ℕ} (h : Radial π r) {I : Type}
    (f : I → S) (a : Port E S → ℝ) (n : ℕ) (hr : ∀ u, u ∈ Set.range f ↔ r u ≤ 2*n+1)
    {z : Levels} (hz : z n = 0) : boundary π f (vary r a z) := by
  intro e u hu hv
  rw [hr] at hu hv
  have := (h e u).1
  exact vary_zero r a z n hz (e,u) (Or.inr (by dsimp; omega))

namespace Net
variable {A : Type} [Fintype E] [Fintype S] [Fintype T] [Fintype A]
    [DecidableEq E] [DecidableEq S] [DecidableEq T] (G : Net E A)
    {π : Wiring E S} {σ : Wiring E T} {r : S → ℕ} {s : T → ℕ}
    {a : Port E S → ℝ} {b : Port E T → ℝ} {x : S} {y : T}

theorem patch_score (h : G.sound) (hr : Radial π r) (hs : Radial σ s)
    {t : ℝ} (ht : t < 1) (ha : ∀ p, |a p| ≤ t) (hb : ∀ p, |b p| ≤ t)
    (hx : r x = 0) (e : E) (n : ℕ) (P : Patch π σ r s a b x y (2*n+1))
    (z : Levels) (hd : InPolydisk z) (hz : z n = 0) :
    G.score π (vary r a z) (e,x) = G.score σ (vary s b z) (e,y) := by
  let u := fun i : Interior r (2*n+1) => i.val
  have hg : Region π σ u P.f (vary r a z) (vary s b z) := by
    refine ⟨Subtype.val_injective,P.inj,?_,?_,
      radial_boundary hr u a n (interior_range _ _) hz,radial_boundary hs P.f b n P.ran hz⟩
    · intro f i
      simp only [vary,u,P.lvl,P.same]
    · intro f i he
      apply P.nextP
      by_contra! hge
      exact he (vary_zero r a z n hz _ (Or.inl (le_antisymm i.property hge)))
  obtain ⟨i,hi,hi'⟩ := P.center
  obtain ⟨j,hj,hj'⟩ := P.nextP e i (by rw [hi,hx]; omega)
  rw [← hi,← hi']
  exact G.score_region hg e i j hj hj' h (vary_in hd ha ht) (vary_in hd hb ht)

theorem local_slope (h : G.sound) (hr : Radial π r) (hs : Radial σ s)
    {t v : ℝ} (ht : t < 1) (hv : |v| ≤ t) (ha : ∀ p, |a p| ≤ t) (hb : ∀ p, |b p| ≤ t)
    (ha' : ∀ p, r p.2 ≠ 0 → a p = v) (hb' : ∀ p, s p.2 ≠ 0 → b p = v)
    (hx : r x = 0) (hy : s y = 0) (e : E) (d : ℕ)
    (P : ∀ n < d, Nonempty (Patch π σ r s a b x y (2*n+1))) :
    |G.slopeP π a (e,x) - G.slopeP σ b (e,y)| ≤ G.eps t d := by
  apply G.slope_close π σ h r s _ _ hx hy a b ht hv ha hb ha' hb' d
  intro z hz n hn h0
  exact G.patch_score h hr hs ht ha hb hx e n (Classical.choice (P n hn)) z hz h0

open HKV.Path

omit [Fintype E] [Fintype S] [Fintype T] in
lemma good_patch {L R : ℕ} (hL : R+R+1 ≤ L)
    (hx : GoodAt π L x) (hy : GoodAt σ L y) (v : ℝ) :
    Nonempty (Patch π σ (level π L x) (level σ L y)
       (fun _ => v) (fun _ => v) x y R) := by
  have hR : R ≤ L := by omega
  refine ⟨⟨via π σ (x:=x) hR y,via_inj π σ hR (by omega) hy,
     via_range π σ hR (by omega) hx y,via_level π σ hR (by omega) hy,fun _ _ => rfl,?_,?_⟩⟩
  · let i : Node π L x R := ⟨x,by simp⟩
    refine ⟨i,rfl,?_⟩
    exact via_word π σ hR hx i [] (by simpa using hR) rfl y
  · intro e i hi
    have hv : level π L x (π e i.val) ≤ R := (adjacent π L x i.val e).1.trans hi
    exact ⟨⟨_,hv⟩,rfl,via_step π σ hR hL hx i ⟨_,hv⟩ e rfl y⟩

theorem good_slope (h : G.sound) {t v : ℝ} (ht : t < 1) (hv : |v| ≤ t) (e : E)
    (d : ℕ) (hx : GoodAt π (4*d+3) x) (hy : GoodAt σ (4*d+3) y) :
    |G.slopeP π (fun _ => v) (e,x) - G.slopeP σ (fun _ => v) (e,y)| ≤ G.eps t d := by
  refine G.local_slope h (radial_level π (4*d+3) x) (radial_level σ (4*d+3) y)
    ht hv (fun _ => hv) (fun _ => hv) (fun _ _ => rfl) (fun _ _ => rfl)
    (level_self _ _ _) (level_self _ _ _) e d ?_
  exact fun n hn => good_patch (by omega) hx hy v

end Net
end HKV
