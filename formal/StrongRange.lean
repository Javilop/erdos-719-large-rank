import LogRange

/- Elementary consequences of the explicit numerical threshold. -/
set_option autoImplicit false
noncomputable section
namespace SuperSauer.LogGain
variable {r t : ℕ} {q L x a s : ℝ}

namespace Range
variable (g : Range r t q L)
include g

theorem fifth : t^5 ≤ r := by
  have b := growth_big g.cutoff
  have d : 1 < growth t := by linarith
  have e : (t:ℝ)^5 < (r:ℝ)+1 := by
    calc
      _ = (t:ℝ)^4 * t := by ring
      _ ≤ growth t * growth t :=
        mul_le_mul (quartic g.cutoff) (by simpa using g.gpow (by decide : 1 ≤ 4))
          (by positivity) (by linarith)
      _ = growth t^2 := (sq _).symm
      _ < growth t^16 := pow_lt_pow_right₀ d (by decide)
      _ ≤ _ := g.size
  exact Nat.le_of_lt_succ (by exact_mod_cast e : t^5 < r+1)

theorem reserve :
    128*192*(boost t:ℝ)*t^2*t ≤ Real.sqrt ((r:ℝ)+1) := by
  have b := growth_big g.cutoff
  have q0 : 1 ≤ growth t := by linarith
  calc
    _ = 24576*growth t^3*(t:ℝ)^3 := by rw [boost_eq]; ring
    _ ≤ growth t * growth t^3 * growth t :=
      mul_le_mul (mul_le_mul_of_nonneg_right b (by positivity))
        (g.gpow (by decide)) (by positivity) (by positivity)
    _ = growth t ^ 5 := by ring
    _ ≤ growth t ^ 8 := pow_le_pow_right₀ q0 (by decide)
    _ ≤ _ := by
      rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
      exact g.size

theorem strong :
    64*((boost t:ℝ)*t^3)^2 ≤ (r:ℝ)+1 := by
  have b := growth_big g.cutoff
  have q0 : 1 ≤ growth t := by linarith
  have a : (boost t:ℝ)*t^3 ≤ growth t^4 := by
    rw [boost_eq,pow_succ (growth t) 3]
    exact mul_le_mul_of_nonneg_left (g.gpow (by decide)) (by positivity)
  calc
    _ ≤ growth t * (growth t^4)^2 := by gcongr;linarith
    _ = growth t^9 := by ring
    _ ≤ _ := (pow_le_pow_right₀ q0 (by decide : 9 ≤ 16)).trans g.size

theorem cubic :
    64*(boost t:ℝ)*t^3 ≤ (r:ℝ)+1 := by
  have b := growth_big g.cutoff
  have a : 1 ≤ (boost t:ℝ)*t^3 := by
    rw [boost_eq]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ g.tone)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ a (by decide : 2 ≠ 0))
    (by norm_num : (0:ℝ) ≤ 64)).trans g.strong

theorem Dupper : (degreeBound t:ℝ) ≤ (boost t:ℝ)*t^3 := by
  have h : (t:ℝ) ≤ (t:ℝ)^3 := le_self_pow₀ g.tone (by decide)
  have he := deg_scale g.two
  linarith [mul_le_mul_of_nonneg_left h (boost_pos t).le, Nat.cast_nonneg (α:=ℝ) (degreeBound t)]

end Range
end SuperSauer.LogGain
