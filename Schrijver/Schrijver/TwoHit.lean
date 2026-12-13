import Schrijver.Stars

/-! # The probability of a specified source on a triple -/
noncomputable section
namespace Schrijver.Triangle
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {a b c i j : V} {d : ℕ}

theorem outdeg (hn : Fintype.card V = d + 1) (p : Tour V) (a : V) :
    2*(∑ i, hit p a i) = d := by
  have hh := p.property.2 a
  rw [deg_complete,hn,Nat.add_sub_cancel] at hh
  have h : (∑ i, hit p a i) = ((p.val a).card:ℝ) := by
    unfold hit
    rw [← sum_filter,show univ.filter (fun i => i ∈ p.val a) = p.val a by ext; simp,
      sum_const,nsmul_eq_mul,mul_one]
  rw [h]
  exact_mod_cast hh

theorem other_hits (hn : Fintype.card V = d+1) (hab : a ≠ b) (p : Tour V) :
    2*(∑ i ∈ (univ.erase a).erase b, hit p a b * hit p a i) =
      ((d:ℝ)-2)*hit p a b := by
  have h := outdeg hn p a
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm,mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ hb,self,zero_add] at h
  have he : hit p a b * hit p a b = hit p a b := by unfold hit; split <;> norm_num
  rw [← mul_sum]
  linarith only [congrArg (fun t => t * hit p a b) h,he]

theorem pair_count (hn : Fintype.card V = d+1) (hd : 1 ≤ d)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    4*((d:ℝ)-1)*pair a b c =
      ((d:ℝ)-2)*tournament (Fintype.card V) := by
  let N := (univ.erase a).erase b
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm,mem_univ _⟩
  have hc : (N.card:ℝ) = d-1 := by
    rw [show N.card = d-1 by
      unfold N
      rw [card_erase_of_mem hb,card_erase_of_mem (mem_univ _),card_univ,hn,Nat.add_sub_cancel],
      Nat.cast_sub hd,Nat.cast_one]
  have h (i) (hi : i ∈ N) : pair a b i = pair a b c := by
    exact (pair_same hac hbc (mem_erase.mp (mem_erase.mp hi).2).1.symm (mem_erase.mp hi).1.symm).symm
  have hs := sum_congr rfl h
  rw [sum_const,nsmul_eq_mul,hc] at hs
  have h1 : 2*(∑ i ∈ N, pair a b i) = ((d:ℝ)-2)*first a b := by
    unfold pair first
    rw [sum_comm,mul_sum,mul_sum]
    exact sum_congr rfl fun p _ => other_hits hn hab p
  rw [hs] at h1
  linarith only [h1,congrArg (fun t => ((d:ℝ)-2)*t) (first_half hab)]

end Schrijver.Triangle
