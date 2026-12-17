import Reduction
import Mathlib.Algebra.Module.Prod

/- Affine paraboloid levels over an odd finite field. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {K : Type*} [Field K]

abbrev W (K : Type*) := K × K × K

def height (d : K) (z : W K) := z.1^2 - d*z.2.1^2 - z.2.2

def along (d : K) (v w : W K) := 2*v.1*w.1 - 2*d*v.2.1*w.2.1 - w.2.2

def quadratic (d : K) (w : W K) := w.1^2 - d*w.2.1^2

theorem difference (d : K) (v w : W K) (a b : K) :
    height d (v + a • w) - height d (v + b • w) =
    (a-b) * ((a+b)*quadratic d w + along d v w) := by
  simp [height,quadratic,along,smul_eq_mul]
  ring

theorem line_two {d : K} (hd : ∀ a : K, a^2 ≠ d) {v w : W K} (hw : w ≠ 0)
    {a b c : K} (hab : a ≠ b) (hac : a ≠ c)
    (e : height d (v + a • w) = height d (v + b • w))
    (e' : height d (v + a • w) = height d (v + c • w)) : b = c := by
  have hb := (mul_eq_zero.mp ((difference d v w a b).symm.trans (sub_eq_zero.mpr e))).resolve_left
    (sub_ne_zero.mpr hab)
  have hc := (mul_eq_zero.mp ((difference d v w a c).symm.trans (sub_eq_zero.mpr e'))).resolve_left
    (sub_ne_zero.mpr hac)
  by_contra ne
  have hq : quadratic d w = 0 := by
    have tmp : (b-c)*quadratic d w = 0 := by
      calc
        _ = ((a+b)*quadratic d w + along d v w) - ((a+c)*quadratic d w + along d v w) := by ring
        _ = _ := by rw [hb,hc,sub_zero]
    exact (mul_eq_zero.mp tmp).resolve_left (sub_ne_zero.mpr ne)
  have y : w.2.1 = 0 := by
    by_contra hn
    apply hd (w.1 / w.2.1)
    rw [div_pow, div_eq_iff (pow_ne_zero _ hn)]
    exact sub_eq_zero.mp hq
  have x : w.1 = 0 := by simpa [quadratic,y] using hq
  have z : w.2.2 = 0 := by simpa [hq,along,x,y] using hb
  apply hw
  exact Prod.ext x (Prod.ext y z)

theorem nonsquare [Fintype K] (h : (1:K) ≠ -1) :
    ∃ d : K, ∀ a : K, a^2 ≠ d := by
  by_contra! h'
  have sur : Function.Surjective (fun a : K => a^2) := h'
  have inj := (Finite.injective_iff_surjective).mpr sur
  apply h
  exact inj (by simp)

end SuperSauer.AffineCap
