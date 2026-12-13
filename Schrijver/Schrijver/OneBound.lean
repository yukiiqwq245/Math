import Schrijver.Integrate
import Schrijver.OneAngle

/-! # The three-quarters bound for one open neighbour -/
noncomputable section
namespace Schrijver.Loop
open Real Finset Port
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v j : V}

theorem one_mean : Angle.mean (fun x => (1+sin x^2)/2) = 3/4 := by
  have h : (fun x : ℝ => (1+sin x^2)/2) = (fun x : ℝ => 1/2*(1+sin x^2)) := by
    ext x; ring
  rw [h,Angle.mean_mul,Angle.mean_add continuous_const (by fun_prop),Angle.mean_const]
  change 1/2*(1+Angle.H 2) = (3:ℝ)/4
  rw [Angle.H_two]
  norm_num

theorem single (he : EvenDegrees G) (h : Single G S v j) :
    Angle.H (deg G v)*F G S ≤ F G (S.erase v)*(3/4) := by
  rw [← one_mean]
  apply integrate he (by fun_prop)
  intro Y _ x hx
  have hh := sum_le_sum (s:=used G Y) (fun m hm => terminal_single he (mem_used.mp hm).1 h hx)
  rwa [sum_const,nsmul_eq_mul] at hh

end Schrijver.Loop
