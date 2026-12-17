import Estimate

/- Endpoint inequalities for the two fixed caps. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {x a b h u : ℝ}

def gap (u h x : ℝ) := (u*x-83/10)*(h-x)^2 - 3*u*x^2

theorem chord (ab : a < b) (ax : a ≤ x) (xb : x ≤ b)
    (pa : 0 ≤ gap u h a) (pb : 0 ≤ gap u h b)
    (rem : 0 ≤ 2*u*h+3*u+83/10-u*(x+a+b)) : 0 ≤ gap u h x := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ab)
  have w : (b-a)*gap u h x =
      (b-x)*gap u h a + (x-a)*gap u h b +
      (b-a)*(x-a)*(b-x)*(2*u*h+3*u+83/10-u*(x+a+b)) := by
    unfold gap
    ring
  rw [w]
  have aa := sub_nonneg.mpr ax
  have bb := sub_nonneg.mpr xb
  have cc := sub_pos.mpr ab
  positivity

theorem min_yield (ax : a ≤ x) (xb : x ≤ b) (bh : b < h)
    (ab : a < b) (pa : 0 ≤ gap u h a) (pb : 0 ≤ gap u h b)
    (rem : 0 ≤ 2*u*h+3*u+83/10-u*(x+a+b)) :
    83/10 ≤ u*x*(1-3*(x/(h-x)^2)) := by
  have hp := chord ab ax xb pa pb rem
  unfold gap at hp
  have hx : 0 < h-x := by linarith
  field_simp
  linarith

theorem small_cut (ax : 6 ≤ x) (xb : x ≤ 35/4) :
    83/10 ≤ 2*x*(1-3*(x/(16-x)^2)) := by
  exact min_yield ax xb (by norm_num) (by norm_num)
    (by norm_num [gap]) (by norm_num [gap]) (by linarith)

theorem large_cut (ax : 35/4 ≤ x) (xb : x ≤ 18) :
    83/10 ≤ 1*x*(1-3*(x/(32-x)^2)) := by
  exact min_yield ax xb (by norm_num) (by norm_num)
    (by norm_num [gap]) (by norm_num [gap]) (by linarith)

end SuperSauer.LogGain
