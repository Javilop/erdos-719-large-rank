import Ticket
import TriLoss

/- Each external face can carry the same probability budget.
Only the base faces share the owner's sampling coin. -/
set_option autoImplicit false
noncomputable section
namespace SuperSauer.LogGain
variable {r t : ℕ} {q L x a s : ℝ}

namespace Range
variable (g : Range r t q L) (h : Scale q L x a s t)
include g h

theorem one_base :
    t*((boost t/x)*(x/(32*boost t*t))) = (1:ℝ)/32 := by
  have hx := h.xpos
  have ht := g.tpos
  have ha := boost_pos t
  field_simp

theorem external_budget :
    ((boost t*s/x)*(x*L*a/16)) = (degreeBound t:ℝ)/(4*((r:ℝ)+1)) := by
  have hx := h.xpos
  have ha := h.apos
  have hl : 0 < L := by linarith [g.bigL]
  have e : (degreeBound t:ℝ) = (boost t:ℝ)*t/4 := by linarith [deg_scale g.two]
  rw [h.eq,g.rate,e]
  field_simp; ring

theorem degree_budget :
    ((r:ℝ)+1)*((boost t*s/x)*(x*L*a/16)) = (degreeBound t:ℝ)/4 := by
  rw [g.external_budget h]
  field_simp

theorem one_ext :
    ((t:ℝ)*(r+1)) * ((boost t/x)*q^2) ≤ 1/64 := by
  have hx := h.xpos
  have h1 := h.large
  have b := g.cubic
  rw [g.rate]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ r+1 by positivity)]

theorem union_budget :
    ((r:ℝ)+1)*((boost t*s/x)*q^2) ≤ (boost t:ℝ)*t^3/((r:ℝ)+1)^2 := by
  have hx := h.xpos
  have ht := g.tpos
  have hq := g.qpos
  have a1 := h.large
  calc
    _ ≤ ((r:ℝ)+1)*((boost t*q/1)*q^2) := by
      gcongr
      exact g.sle h
    _ = _ := by rw [g.rate];field_simp

end Range
end SuperSauer.LogGain
