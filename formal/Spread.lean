import Averages
import Interpolate

/- Two moments suffice to control the number of zero coefficients. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
open scoped Classical
variable {K I : Type*} [Field K] [Fintype K] [DecidableEq I] [Fintype I]

def zeros (c : I → K) := ∑ i, flag (c i = 0)
def meanZero (K I : Type*) [Fintype K] [Fintype I] := (Fintype.card I:ℝ) / Fintype.card K

theorem coord (i : I) :
    pr (fun c : I → K => c i = 0) = 1 / Fintype.card K := by
  apply pr_uniform (fun c : I → K => c i) 0
  intro w
  refine ⟨Equiv.addRight (Pi.single i w),fun c => ?_⟩
  change (c + (Pi.single i w : I → K) : I → K) i = w ↔ _
  simp

theorem pair_coord (i j : I) (hn : i ≠ j) :
    av (fun c : I → K => flag (c i = 0) * flag (c j = 0)) = 1 / (Fintype.card K:ℝ)^2 := by
  let f (c : I → K) := (c i,c j)
  have he (c : I → K) :
      flag (c i = 0) * flag (c j = 0) = flag (f c = 0) := by
    by_cases h : c i = 0 <;> simp [h,f,flag,Prod.ext_iff]
  simp_rw [he]
  have card : (Fintype.card (K × K):ℝ) = (Fintype.card K:ℝ)^2 := by
    rw [Fintype.card_prod,Nat.cast_mul,sq]
  rw [← card]
  apply pr_uniform f 0
  intro w
  refine ⟨Equiv.addRight (Pi.single i w.1 + Pi.single j w.2),fun c => ?_⟩
  change f (c + (Pi.single i w.1 + Pi.single j w.2)) = w ↔ _
  simp [f,Prod.ext_iff,hn,Ne.symm hn]

theorem zero_first : av (fun c : I → K => zeros c) = meanZero K I := by
  unfold zeros
  rw [av_sum univ (fun i (c : I → K) => flag (c i = 0))]
  have e (i : I) : av (fun c : I → K => flag (c i = 0)) = 1 / Fintype.card K := coord i
  simp [e,meanZero,div_eq_mul_inv]

theorem zero_second : av (fun c : I → K => zeros c ^ 2) ≤ meanZero K I ^ 2 + meanZero K I := by
  let f (i j : I) (c : I → K) := flag (c i = 0) * flag (c j = 0)
  let q := (Fintype.card K:ℝ)
  let r := (Fintype.card I:ℝ)
  have pos : 0 < q := by unfold q;positivity
  have eq (c : I → K) : zeros c ^ 2 = ∑ i, ∑ j, f i j c := by
    simp only [zeros,sq,sum_mul,mul_sum,f]
    rw [sum_comm]
  simp_rw [eq]
  rw [av_sum univ (fun i c => ∑ j, f i j c)]
  have step (i j : I) : av (f i j) ≤ 1/q^2 + if i=j then 1/q else 0 := by
    by_cases h : i = j
    · subst j
      have hh : f i i = fun c : I → K => flag (c i = 0) := by
        funext c; unfold f flag;split <;> norm_num
      rw [hh,if_pos rfl]
      have h' : av (fun c : I → K => flag (c i = 0)) = 1/q := coord i
      rw [h']
      exact le_add_of_nonneg_left (by positivity)
    rw [if_neg h,add_zero]
    exact (pair_coord i j h).le
  calc
    _ ≤ ∑ i : I, ∑ j : I, (1/q^2 + if i=j then 1/q else 0) := by
      refine sum_le_sum fun i _ => ?_
      rw [av_sum univ (f i)]
      exact sum_le_sum (fun j _ => step i j)
    _ = _ := by
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,mem_univ,if_true]
      unfold meanZero
      dsimp only [q]
      ring

theorem zero_dispersion :
    av (fun c : I → K => (zeros c - meanZero K I)^2) ≤ meanZero K I := by
  let m := meanZero K I
  have eq (c : I → K) : (zeros c - m)^2 = zeros c ^ 2 - (2*m)*zeros c + m^2 := by ring
  change av (fun c : I → K => (zeros c - m)^2) ≤ m
  simp only [eq,av_add,av_sub,av_mul,av_const,zero_first]
  unfold m
  linarith only [zero_second (K:=K) (I:=I)]

end SuperSauer.AffineCap
