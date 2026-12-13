import Schrijver.Deletion
import Schrijver.Conditional

/-! # Only free ends paired with ordinary ends can participate -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v i : V}
  {T : Finset (V × V)} {m : Sys V}

def live (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) :=
  (slots G S v).filter (fun x => m x.1 x.2 ∉ free G S v x.1)

theorem live_rows (h : i ∈ near G S v) (m : Sys V) :
    rows (live G S v m) i = freeOut (free G S v i) (m i) := by
  ext j
  simp only [mem_rows,live,mem_filter,mem_slots,h,true_and,freeOut]

theorem live_sub (G : SimpleGraph V) (S : Finset V) (v : V) (m : Sys V) :
    live G S v m ⊆ slots G S v := filter_subset _ _

theorem feasible_live (hm : m ∈ systems G) (ht : T ∈ feasible G S v m) :
    T ⊆ live G S v m := by
  obtain ⟨ht,⟨X,hx⟩⟩ := mem_feasible.mp ht
  obtain ⟨hu,hi⟩ := mem_terms.mp ht
  obtain ⟨hx,hp⟩ := mem_completions.mp hx
  rintro ⟨i,j⟩ hij
  have he := hu hij
  have h1 := (mem_slots.mp he).2
  have hn : m i j ≠ j := ((mem_systems.mp hm i).move _).mpr (free_sub _ _ _ _ h1)
  refine mem_filter.mpr ⟨he,fun h => ?_⟩
  have hh : (i,m i j) ∈ bits X ∪ T := (hp (i,j)).mpr (mem_union_right _ hij)
  rcases mem_union.mp hh with h2|h2
  · exact (mem_sdiff.mp h).2 (hx.sub i (mem_bits.mp h2))
  · exact hn (congrArg Prod.snd (hi h2 hij rfl))

def values (G : SimpleGraph V) (S : Finset V) (v : V) (t : ℝ) (x : V × V) :=
  t / (q G S v x.1:ℝ)

def cap (G : SimpleGraph V) (S : Finset V) (v i : V) (p : V → V) (t : ℝ) :=
  √(1+traffic (free G S v i) p*(t/q G S v i)^2)

theorem loc_live (h : i ∈ near G S v) (m : Sys V) (t : ℝ) :
    Patterns.loc Prod.fst (live G S v m) (values G S v t) i = cap G S v i (m i) t := by
  have h1 (x : V × V) (hx : x ∈ (live G S v m).filter (fun x => x.1=i)) :
      values G S v t x ^ 2 = (t/q G S v i)^2 := by
    rw [values,(mem_filter.mp hx).2]
  rw [Patterns.loc,sum_congr rfl h1,sum_const,nsmul_eq_mul,row_count,live_rows h,cap,traffic]

theorem no_loc (h : i ∉ near G S v) (m : Sys V) (w : V × V → ℝ) :
    Patterns.loc Prod.fst (live G S v m) w i = 1 := by
  have hx : (live G S v m).filter (fun x => x.1 = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨a,b⟩ hu
    obtain ⟨hu,ha⟩ := mem_filter.mp hu
    change a = i at ha
    subst a
    exact h (mem_slots.mp (live_sub _ _ _ _ hu)).1
  rw [Patterns.loc,hx,sum_empty,add_zero,sqrt_one]

theorem terminal_bound (hm : m ∈ systems G) (S : Finset V) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    Patterns.mass (feasible G S v m) (values G S v t) ≤
    ∏ i ∈ near G S v, cap G S v i (m i) t := by
  refine (Patterns.mass_bound (valid hm S v) (fun _ h => feasible_live hm h)
    (show ∀ x ∈ live G S v m, 0 ≤ values G S v t x from fun _ _ => by unfold values; positivity)).trans_eq ?_
  rw [Patterns.bound,← prod_subset (subset_univ (near G S v)) (fun i _ hi => no_loc hi m (values G S v t))]
  exact prod_congr rfl fun _ hi => loc_live hi _ _

end Schrijver.Loop
