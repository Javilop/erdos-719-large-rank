import CutEndpoints

/- Two alternatives for the local finite-field construction. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {x h t : ℝ}

theorem cut_data (ht : 64 ≤ t) (hx : 6 ≤ x) (hi : x < 18) :
    ∃ h u : ℕ, ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 1/5 ∧ 1 ≤ ε*t ∧
      2*h*u = 64 ∧ x < h ∧ x ≤ ε*((h:ℝ)-x)^2 ∧
        83/10 ≤ (u:ℝ)*x*(1-3*ε) := by
  have hp : 0 < x := by linarith
  by_cases a : x ≤ 35/4
  · have d : 0 < 16-x := by linarith
    refine ⟨16,2,x/(16-x)^2,by positivity,?_,?_,rfl,?_,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 29/4 by norm_num)
        (show 29/4 ≤ 16-x by linarith)]
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_self_le_mul_self d.le (show 16-x ≤ 10 by linarith),
        mul_le_mul hx ht (by norm_num) hp.le]
    · norm_num; linarith
    · norm_num
      rw [div_mul_cancel₀ _ (by positivity)]
    · push_cast
      exact small_cut hx a
  · have a' : 35/4 ≤ x := by linarith
    have d : 0 < 32-x := by linarith
    refine ⟨32,1,x/(32-x)^2,by positivity,?_,?_,rfl,?_,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 14 by norm_num)
        (show 14 ≤ 32-x by linarith)]
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_self_le_mul_self d.le (show 32-x ≤ 93/4 by linarith),
        mul_le_mul a' ht (by norm_num) hp.le]
    · norm_num; linarith
    · norm_num
      rw [div_mul_cancel₀ _ (by positivity)]
    · push_cast
      exact large_cut a' hi.le

end SuperSauer.LogGain
