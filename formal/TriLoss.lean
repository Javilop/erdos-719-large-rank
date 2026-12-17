import StrongRange

/- Scalar budgets for the three pruning tests. -/
set_option autoImplicit false
noncomputable section
namespace SuperSauer.LogGain
variable {r t : ℕ} {q L x a s : ℝ}

namespace Range
variable (g : Range r t q L)
include g

theorem tiny :
    ((t:ℝ)*t*4)*((t:ℝ)/(L*growth t)) ≤ 1/64 := by
  have b := growth_big g.cutoff
  have h := g.gpow (by decide : 3 ≤ 4)
  have hg : 0 < growth t := by linarith
  rw [g.scale, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [h,hg]

theorem single : (t:ℝ)/(L*growth t) ≤ 1 := by
  have b := growth_big g.cutoff
  have h := g.gpow (by decide : 1 ≤ 4)
  have hg : 0 < growth t := by linarith
  rw [pow_one] at h
  rw [g.scale,div_le_iff₀ (by positivity)]
  linarith

theorem tri_loss : (degreeBound t:ℝ)/4 *
    ((degreeBound t:ℝ)/(4*((r:ℝ)+1)) + (boost t:ℝ)*t^3/((r:ℝ)+1)^2) ≤ 1/16 := by
  let k := (r:ℝ)+1
  let z := (boost t:ℝ)*t^3
  have k1 : 1 ≤ k := by unfold k; simp
  have kp : 0 < k := by linarith
  have hn : 0 ≤ z := by unfold z; positivity
  have d : (degreeBound t:ℝ) ≤ z := g.Dupper
  have e : (degreeBound t:ℝ)/(4*k) ≤ z/k :=
    (div_le_div_of_nonneg_right d (by positivity : 0 ≤ 4*k)).trans
      (div_le_div_of_nonneg_left hn kp (by linarith))
  have f : z/k^2 ≤ z/k :=
    div_le_div_of_nonneg_left hn kp (le_self_pow₀ k1 (by decide))
  calc
    _ ≤ z/4 * (z/k + z/k) :=
      mul_le_mul (div_le_div_of_nonneg_right d (by norm_num)) (add_le_add e f)
        (by positivity) (by positivity)
    _ = z^2/(2*k) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have h : 64*z^2 ≤ k := g.strong
      linarith [sq_nonneg z]

end Range
end SuperSauer.LogGain
