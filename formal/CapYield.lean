import Estimate

/- Effect of the integer number of disjoint rounds. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {ε R Q H T V : ℝ} {r q h t u : ℕ}

theorem round_count (hh : 0 < h) (div : u = t/(2*h)) (rem : 2*(h:ℝ) ≤ ε*t) :
    2*h*u ≤ t ∧ (1-ε)*t ≤ 2*(h:ℝ)*u := by
  refine ⟨by rw [div]; exact Nat.mul_div_le _ _,?_⟩
  have div_lt : t < (u+1)*(2*h) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*h)).mp (by omega)
  have fine : (t:ℝ) < ((u:ℝ)+1)*(2*h) := by exact_mod_cast div_lt
  linarith

theorem round_yield (he : 0 < ε)
    (hr : 0 < R) (hq : 0 < Q) (ht : 0 ≤ T) (hu : 0 ≤ V)
    (left : (1-ε)*T ≤ 2*H*V) (right : H*Q ≤ (1+2*ε)*R) :
    (1-3*ε)*(T/(2*R)) ≤ V/Q := by
  have a : (1-3*ε)*(1+2*ε) ≤ 1-ε := by nlinarith [sq_nonneg ε]
  have low : (1-3*ε)*(1+2*ε)*T*Q ≤ 2*H*V*Q := by
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right a ht).trans left) hq.le
  have high := mul_le_mul_of_nonneg_right right hu
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hq]
  apply le_of_mul_le_mul_left _ (show 0 < 1+2*ε by positivity)
  linarith

theorem density_size (he : 0 < ε) (small : ε ≤ 1/16)
    (hr : 0 < R) (ht : 0 ≤ T) (b : T^2 ≤ R) (e : 1 ≤ ε*T) :
    0 ≤ (1-7*ε)*(T/(2*R)) ∧ (1-7*ε)*(T/(2*R)) ≤ ε := by
  have a : 0 ≤ 1-7*ε := by linarith
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 1*(T/(2*R)) := by gcongr; linarith
    _ ≤ ε := by
      rw [one_mul,div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right e ht,mul_le_mul_of_nonneg_left b he.le,
        show 0 ≤ ε*R by positivity]

theorem three_losses (he : 0 < ε) (small : ε ≤ 1/16) :
    1-7*ε ≤ (1-3*ε)*(1-3*ε)*(1-ε) := by
  have a : 0 ≤ ε^2*(15-9*ε) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem many_yield (he : 0 < ε) (small : ε ≤ 1/16)
    (hr : 0 < R) (hq : 0 < Q) (ht : 0 ≤ T) (hu : 0 ≤ V)
    (left : (1-ε)*T ≤ 2*H*V) (right : H*Q ≤ (1+2*ε)*R)
    {ρ : ℝ} (hρ : ρ = (1-7*ε)*(T/(2*R))) (le : ρ ≤ ε) :
    ρ ≤ V*((1-3*ε)/Q)*(1-ρ) := by
  have a := round_yield he hr hq ht hu left right
  have l : 0 ≤ 1-3*ε := by linarith
  have m : 0 ≤ 1-ε := by linarith
  calc
    ρ = (1-7*ε)*(T/(2*R)) := hρ
    _ ≤ (1-3*ε)*(1-3*ε)*(1-ε)*(T/(2*R)) :=
      mul_le_mul_of_nonneg_right (three_losses he small) (by positivity)
    _ = (1-3*ε)*((1-3*ε)*(T/(2*R)))*(1-ε) := by ring
    _ ≤ (1-3*ε)*(V/Q)*(1-ρ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a l) (by linarith) m (by positivity)
    _ = _ := by ring

end SuperSauer.AffineCap
