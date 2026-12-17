import Estimate

/- Rounding and concentration for the number of zero coordinates. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {z ε : ℝ} {U t q r : ℕ}

theorem round_cut (he : 0 < ε) (small : ε ≤ 1/16)
    (hl : 1 ≤ ε^3*z) (hz : 0 < z) :
    ∃ h : ℕ, z < h ∧ z ≤ ε*((h:ℝ)-z)^2 ∧ (h:ℝ) ≤ (1+2*ε)*z := by
  let y := (1+ε)*z
  let h := ⌈y⌉₊
  have ly : y ≤ (h:ℝ) := Nat.le_ceil y
  have hy : (h:ℝ) < y+1 := Nat.ceil_lt_add_one (by unfold y; positivity)
  have he3 : ε^3 ≤ ε := by
    calc
      ε^3 ≤ ε^1 := pow_le_pow_of_le_one he.le (by linarith) (by decide)
      _ = ε := by ring
  have one : 1 ≤ ε*z := hl.trans (mul_le_mul_of_nonneg_right he3 hz.le)
  unfold y at ly hy
  have lo : ε*z ≤ (h:ℝ)-z := by linarith
  refine ⟨h,by linarith,?_,by linarith⟩
  calc
    z ≤ z*(ε^3*z) := le_mul_of_one_le_right hz.le hl
    _ = ε*(ε*z)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo _) he.le

theorem available_cut (he : 0 < ε) (small : ε ≤ 1/16) (hq : 0 < q)
    (hu : 1 ≤ ε^3*U) (lim : 12*(U:ℝ) ≤ ε*t)
    (lo : q*U ≤ r) (hi : r < 3*q*U) :
    ∃ h : ℕ, 0 < h ∧ (r:ℝ)/q < h ∧
      (r:ℝ)/q ≤ ε*((h:ℝ)-(r:ℝ)/q)^2 ∧
      (h:ℝ)*q ≤ (1+2*ε)*r ∧ 2*(h:ℝ) ≤ ε*t := by
  have low : (U:ℝ) ≤ (r:ℝ)/q := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast lo
  have high : (r:ℝ)/q ≤ 3*U := by
    rw [div_le_iff₀ (by positivity), mul_right_comm]
    exact_mod_cast hi.le
  have u : 0 < (U:ℝ) := pos_of_mul_pos_right (by linarith : 0 < ε^3*U) (by positivity)
  have hp := lt_of_lt_of_le u low
  obtain ⟨h,a,b,c⟩ := round_cut he small
    (hu.trans (mul_le_mul_of_nonneg_left low (by positivity))) hp
  have hp' : 0 < h := by exact_mod_cast (hp.trans a)
  have c' := c.trans (mul_le_mul_of_nonneg_left high (by positivity))
  refine ⟨h,hp',a,b,?_,?_⟩
  · rw [← mul_div_assoc] at c
    exact (le_div_iff₀ (by positivity)).mp c
  · have w := mul_le_mul_of_nonneg_right
      (show 1+2*ε ≤ 2 by linarith) (show (0:ℝ) ≤ 3*U by positivity)
    linarith

end SuperSauer.AffineCap
