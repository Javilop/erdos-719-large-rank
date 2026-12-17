import Rates
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases

/- Numerical bounds for the dyadic reduction. The function 'tail' gives
the remaining geometric series by a finite difference identity. -/
set_option autoImplicit false
noncomputable section
namespace SuperSauer
variable {r t j : ℕ} {q L : ℝ}

def levels (r t : ℕ) := (Nat.log 2 (r+1) + 1)*(t-1)
def stepScale (t j : ℕ) : ℝ := 2 ^ (j / (t-1))
def tail (t j : ℕ) : ℝ :=
  (2 * ((t-1:ℕ):ℝ) - (j % (t-1):ℕ)) / stepScale t j

theorem stepScale_one (t j : ℕ) : 1 ≤ stepScale t j :=
  one_le_pow₀ (by norm_num)
theorem stepScale_bound (t j : ℕ) : (stepScale t j)^(t-1) ≤ 2^j := by
  rw [stepScale,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _)

theorem tail_zero (t : ℕ) : tail t 0 = 2 * ((t-1:ℕ):ℝ) := by
  simp [tail,stepScale]

theorem tail_nonneg (ht : 2 ≤ t) (j : ℕ) : 0 ≤ tail t j := by
  have e : ((j % (t-1) : ℕ):ℝ) < ((t-1:ℕ):ℝ) := by
    exact_mod_cast Nat.mod_lt j (show 0 < t-1 by omega)
  exact div_nonneg (by linarith [(show 0 ≤ ((t-1:ℕ):ℝ) by positivity)])
    (zero_le_one.trans (stepScale_one _ _))

theorem tail_step (ht : 2 ≤ t) (j : ℕ) :
    tail t j = 1 / stepScale t j + tail t (j+1) := by
  let d := t - 1
  have hd : 0 < d := by unfold d; omega
  have h1 := Nat.div_add_mod j d
  have h2 := Nat.div_add_mod (j+1) d
  have hj := Nat.mod_lt j hd
  change (2 * (d:ℝ) - (j%d:ℕ)) / 2^(j/d) =
    (1:ℝ) / 2^(j/d) + (2 * (d:ℝ) - ((j+1)%d:ℕ)) / 2^((j+1)/d)
  rw [Nat.succ_div] at h2 ⊢
  split_ifs at h2 ⊢ with h
  · rw [Nat.mul_add,Nat.mul_one] at h2
    have hm : j % d + 1 = d := by omega
    have hn : (j+1) % d = 0 := by omega
    have hm' : ((j % d : ℕ):ℝ) + 1 = d := by exact_mod_cast hm
    rw [pow_succ, hn,Nat.cast_zero, ← hm']
    ring
  · simp only [Nat.add_zero] at h2 ⊢
    have hm : (j+1)%d = j%d + 1 := by omega
    rw [hm,Nat.cast_add,Nat.cast_one]
    ring

theorem dyadic_log_bound (n : ℕ) : (n+1)^2 ≤ 4 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 2
    · interval_cases n <;> decide
    rw [pow_succ (2:ℕ)]
    nlinarith

theorem levels_large (r t : ℕ) : ((r:ℝ)+1)^(t-1) ≤ (2:ℝ)^levels r t := by
  have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+1)
  rw [levels,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast u.le

end SuperSauer
