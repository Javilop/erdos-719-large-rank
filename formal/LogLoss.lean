import LogDelete
import StrongRange
import CutBudget

/- The loss on reserved faces is at most 1/256 per packing member. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {d n r t : ℕ} {q L p : ℝ}

theorem factor_loss (g : Range r t q L) (hpk : p*((r:ℝ)+1) ≤ t) :
    factor r t L p ≤ (r:ℝ)+1 + 2 + t/64 - p*((r:ℝ)+1)/2 + 1/256 := by
  let k := (r:ℝ)+1
  let R := 192*(boost t:ℝ)*t^2*Real.sqrt k
  have kp : 0 < k := by unfold k; positivity
  have rh : 128*R*t ≤ k := by
    have e := mul_le_mul_of_nonneg_right g.reserve (Real.sqrt_nonneg k)
    unfold R k
    unfold k at e
    rw [← sq,Real.sq_sqrt (by positivity)] at e
    linarith only [e]
  have rn : 0 ≤ R := by unfold R; positivity
  have lo : p/2*R ≤ 1/256 := by
    apply le_of_mul_le_mul_right _ kp
    have le := mul_le_mul_of_nonneg_left hpk rn
    change 128*R*t ≤ k at rh
    change R*(p*k) ≤ R*t at le
    linarith only [le,rh]
  unfold factor
  rw [g.scale]
  unfold R k at lo
  linarith only [lo]

theorem fixed_loss (g : Range r t q L) (hd : t = 64*d) :
    factor r t L (explicitRate d r) ≤ (r:ℝ)+1+2-3*d := by
  have e : explicitRate d r * ((r:ℝ)+1) = 81*(d:ℝ)/10 := by
    unfold explicitRate
    field_simp
  have w : (t:ℝ) = 64*d := by exact_mod_cast hd
  have s : 1 ≤ (d:ℝ) := by
    exact_mod_cast (show 1 ≤ d by have := g.cutoff; omega)
  apply (factor_loss (p:=explicitRate d r) g (by linarith only [e,w,s])).trans
  linarith only [e,s,w]

end SuperSauer.LogGain
