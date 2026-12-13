import Schrijver.SineMoments

/-! # The polynomial mean and its exponential tangent -/
noncomputable section
namespace Schrijver.Circular
open Real Finset Port Network Loop
open scoped Classical

open MeasureTheory
open scoped ENNReal

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S T : Finset V}
  {v i j : V} {x y : V → ℝ} {d m n : ℕ}


def nodeMean (m c : ℝ) :=
  (1-c)*sineM m 1 + (1/2-c/3)*sineM m 2 + (1/3-8*c/45)*sineM m 3

def edgeMean (m : ℝ) :=
  tanM m 1 ^ 2/2 + tanM m 2 ^ 2/4 + tanM m 3 ^ 2/6 + 5*tanM m 4 ^ 2

def meanGain (m c : ℝ) := m * nodeMean m c - m*(m-1)/2 * edgeMean m

theorem node_avg (c : ℝ) (hi : i ∈ S) :
    Avg S (fun x => node c (sin (x i)^2)) (nodeMean S.card c) := by
  have h := (((sine_avg hi 1).scale (1-c)).add
    ((sine_avg hi 2).scale (1/2-c/3))).add ((sine_avg hi 3).scale (1/3-8*c/45))
  simpa only [pow_one,node,nodeMean] using h

theorem edge_avg {a : V × V} (ha : a ∈ web S) (hm : 7 ≤ S.card) :
    Avg S (fun x => penalty (burden x a.1 a.2)) (edgeMean S.card) := by
  obtain ⟨hi,hj,hn⟩ := mem_web ha
  have step (k : ℕ) (hk : k ≤ 4) := tan_avg hi hj hn (k:=k) (by omega)
  have h := ((((step 1 (by decide)).scale (1/2)).add
    ((step 2 (by decide)).scale (1/4))).add
    ((step 3 (by decide)).scale (1/6))).add ((step 4 (by decide)).scale 5)
  exact h.congr (fun _ => by simp only [pow_one,penalty]; ring) (by unfold edgeMean; ring)

theorem total_avg (c : ℝ) (hm : 7 ≤ S.card) :
    Avg S (total c S) (meanGain S.card c) := by
  have hn := avg_sum (S:=S) (D:=S) (U:=fun i x => node c (sin (x i)^2))
    (A:=fun _ => nodeMean S.card c) (fun i hi => node_avg c hi)
  have he := avg_sum (S:=S) (D:=web S) (U:=fun a x => penalty (burden x a.1 a.2))
    (A:=fun _ => edgeMean S.card) (fun a ha => edge_avg ha hm)
  unfold total
  simpa only [sum_const,nsmul_eq_mul,web_count,meanGain] using hn.sub he

theorem tangent_avg (c t : ℝ) (hm : 7 ≤ S.card) :
    Avg S (fun x => exp t * (1 + total c S x - t))
      (exp t * (1 + meanGain S.card c - t)) :=
  (((avg_const S 1).add (total_avg c hm)).sub (avg_const S t)).scale (exp t)

end Schrijver.Circular
