import CapCost

/- Error estimates for the coefficient 1/4. -/
set_option autoImplicit false
open Real
noncomputable section
namespace SuperSauer
variable {r t : ℕ} {q C δ : ℝ}

def required (r t : ℕ) (δ : ℝ) := (1/2-δ) * (t:ℝ) / (r+1)

theorem required_nonneg (hδ : δ ≤ 1/2) (r t : ℕ) : 0 ≤ required r t δ := by
  have : 0 ≤ 1/2 - δ := by linarith
  unfold required
  positivity

theorem factor_estimate (g : Regime r t q (C*t)) (hC : 1024 ≤ C)
    (hδ : 0 < δ) (hsmall : δ ≤ 1/2)
    (hcost : 64 ≤ δ*C) (ht : 2 ≤ δ*t) :
    factor r t (C*t) (required r t δ) ≤ (r:ℝ)+1 - (1/4-3*δ)*t := by
  have ht0 := g.tpos
  have hC0 : 0 < C := by linarith
  have hb : (C*(t:ℝ))^4 ≤ (r:ℝ)+1 :=
    (pow_le_pow_right₀ (by linarith [g.bigL] : 1 ≤ C*(t:ℝ))
      (show 4 ≤ t+2 by have := g.two;omega)).trans g.rank
  let k := (r:ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  have hs : (C*(t:ℝ))^2 ≤ sqrt k := by
    rw [le_sqrt (by positivity) hk.le, ← pow_mul]
    exact hb
  have cost : 64*(t:ℝ)^2/(C*t) ≤ δ*t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hcost (sq_nonneg (t:ℝ))]
  have hh : 96*(t:ℝ)^2 ≤ δ * sqrt k := by
    have d : 96 ≤ δ*C^2 := by nlinarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hδ.le)
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right d (sq_nonneg _)
  have he : 96*(t:ℝ)^2 * sqrt k ≤ δ*k := by
    apply le_trans (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _))
    rw [mul_assoc, mul_self_sqrt hk.le]
  let p := required r t δ
  have hp : 0 ≤ p := required_nonneg hsmall _ _
  have ep : p * k = (1/2-δ)*t := div_mul_cancel₀ _ hk.ne'
  have saving : (1/4-δ)*t ≤ p/2 * (k - 96*(t:ℝ)^2*sqrt k) := by
    calc
      _ ≤ ((1/2-δ)*t)*(1-δ)/2 := by
        nlinarith only [mul_nonneg (sq_nonneg δ) ht0.le, mul_nonneg hδ.le ht0.le]
      _ = p/2 * (k - δ*k) := by rw [← ep]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left he k) (by positivity)
  change k + 2 + 64*(t:ℝ)^2/(C*t) - p/2 * (k - 96*(t:ℝ)^2*sqrt k) ≤ k - _
  linarith only [cost,saving,ht]

end SuperSauer
