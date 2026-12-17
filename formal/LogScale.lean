import Reduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- A choice of parameters for transferring density bounds. -/
set_option autoImplicit false
open Finset Filter Real Sauer
noncomputable section
namespace SuperSauer

private theorem log_square (x : ℝ) (hx : 0 < x) (h : 100 ≤ log x) :
    (log x)^2 ≤ x := by
  let y := log x
  have a : y ≤ exp (y/2) := by
    have d : exp (y/2) = exp (y/4) * exp (y/4) := by rw [← exp_add];congr 1;ring
    have hi : 100 ≤ y := h
    have e : y/4 + 1 ≤ exp (y/4) := add_one_le_exp _
    rw [d]
    nlinarith
  have e : y^2 ≤ exp (y/2)^2 := pow_le_pow_left₀ (by change 0 ≤ log x;linarith) a 2
  rw [sq (exp (y/2)),← exp_add, show y/2+y/2=y by ring] at e
  simpa only [y,exp_log hx] using e

def gain (r : ℕ) := log ((r:ℝ)+1) / log (log ((r:ℝ)+1))

theorem log_choice (r : ℕ) (C : ℝ) (N : ℕ) (hC : 1024 ≤ C)
    (hr : 1 < (r:ℝ)+1)
    (hy : 100 + C * exp 4 + N ≤ log (log ((r:ℝ)+1))) :
    ∃ t : ℕ, N ≤ t ∧ 2 ≤ t ∧ gain r ≤ t ∧
      Regime r t ((t:ℝ)/(r+1)) (C*t) := by
  let k := (r:ℝ)+1
  let x := log k
  let y := log x
  have hc : 0 < C := by linarith
  have e : 0 < C*exp 4 := by positivity
  have h0 : 100 + C*exp 4 + N ≤ y := hy
  have hy1 : 100 ≤ y := by linarith [(show 0 ≤ (N:ℝ) by positivity)]
  have dy : 0 < y-1 := by linarith
  have hy2 : 0 < y := by linarith
  have hx : 0 < x := log_pos hr
  have yx : y^2 ≤ x := log_square x hx hy1
  let t := ⌊x/(y-1)⌋₊
  have h1 : y ≤ x/y := by rw [le_div_iff₀ hy2];nlinarith
  have h2 : x/y ≤ t := by
    have h : x/y + 1 ≤ x/(y-1) := by
      rw [le_div_iff₀ dy]
      field_simp
      nlinarith
    have h' : x/(y-1) ≤ (t:ℝ)+1 := (Nat.lt_floor_add_one _).le
    linarith only [h,h']
  have ht : 2 ≤ t := by
    have : 2 ≤ (t:ℝ) := by linarith only [hy1,h1,h2]
    exact_mod_cast this
  have hn : N ≤ t := by
    have : (N:ℝ) ≤ t := by linarith only [h0,e,h1,h2]
    exact_mod_cast this
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ta : (t:ℝ)*(y-1) ≤ x := (le_div_iff₀ dy).mp (Nat.floor_le (by positivity))
  have tc : ((t:ℝ)+2)*(y-4) ≤ x := by nlinarith only [ta,h1,h2,hy2]
  have ex : exp y = x := exp_log hx
  have cap : log (C*(t:ℝ)) ≤ y-4 := by
    rw [log_le_iff_le_exp (by positivity),exp_sub,ex,le_div_iff₀ (exp_pos _)]
    have small : C*exp 4 ≤ y-1 := by linarith [show (0:ℝ) ≤ N by positivity]
    linarith only [ta,mul_le_mul_of_nonneg_left small tp.le]
  refine ⟨t,hn,ht,h2,⟨ht,?_,mul_le_mul_of_nonneg_right hC tp.le,rfl⟩⟩
  rw [← log_le_log_iff (by positivity) (by linarith),log_pow]
  push_cast
  exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans tc

theorem regime_eventually (C : ℝ) (N : ℕ) (hC : 1024 ≤ C) :
    ∀ᶠ r : ℕ in atTop, ∃ t : ℕ, N ≤ t ∧ 2 ≤ t ∧ gain r ≤ t ∧
      Regime r t ((t:ℝ)/(r+1)) (C*t) := by
  have tend : Tendsto (fun r : ℕ => (r:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun r : ℕ => (r:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have tend' : Tendsto (fun r : ℕ => log (log ((r:ℝ)+1))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tend)
  filter_upwards [tend.eventually (eventually_gt_atTop 1),
    tend'.eventually (eventually_ge_atTop (100 + C * exp 4 + N))] with r hr hy
  exact log_choice r C N hC hr hy

end SuperSauer
