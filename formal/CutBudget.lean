import CutData

/- Density targets before and after the random labelling. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {d r q t : ℕ} {u ε ρ : ℝ}

def target (d r : ℕ) := 33*(d:ℝ)/(4*r)
def explicitRate (d r : ℕ) := 81*(d:ℝ)/(10*((r:ℝ)+1))

theorem target_small (ht : 64 ≤ t) (hd : t = 64*d) (hr : t^5 ≤ r) :
    target d r ≤ 1/256 := by
  have htp : 0 < t := by omega
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have tt := (Nat.pow_le_pow_right htp (show 2 ≤ 5 by decide)).trans hr
  have a : (t:ℝ) = 64*d := by exact_mod_cast hd
  have b : (64:ℝ) ≤ t := by exact_mod_cast ht
  have c : (t:ℝ)^2 ≤ r := by exact_mod_cast tt
  unfold target
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right b (show 0 ≤ (t:ℝ) by positivity)]

theorem enough (hr : 0 < r)
    (hy : 83/10 ≤ u*((r:ℝ)/q)*(1-3*ε)) (small : target d r ≤ 1/256) :
    target d r ≤ u*d*((1-3*ε)/q)*(1-target d r) := by
  have h : (83/10)*(255/256) ≤ u*((r:ℝ)/q)*(1-3*ε)*(1-target d r) :=
    mul_le_mul hy (by linarith) (by norm_num) (by linarith)
  have a := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) d)
  conv => lhs; unfold target
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*((83/10)*(255/256)*(d:ℝ)) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    _ ≤ 4*(u*((r:ℝ)/q)*(1-3*ε)*(1-target d r)*d) := mul_le_mul_of_nonneg_left a (by norm_num)
    _ = _ := by ring

theorem survives (ht : 64 ≤ t) (hr : 0 < r) (d : ℕ) :
    explicitRate d r ≤ target d r * (1-1/(t:ℝ)) := by
  have a : (64:ℝ) ≤ t := by exact_mod_cast ht
  have b := one_div_le_one_div_of_le (show (0:ℝ) < 64 by norm_num) a
  unfold explicitRate target
  calc
    _ ≤ 81*(d:ℝ)/(10*r) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = (81/10)*((d:ℝ)/r) := by ring
    _ ≤ (33/4)*(1-1/(t:ℝ))*((d:ℝ)/r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end SuperSauer.LogGain
