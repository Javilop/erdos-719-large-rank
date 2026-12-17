import Rates
import Triangle
import Mathlib.Analysis.Real.Sqrt

/- The logarithmic regime. The inequalities retain slack for all t ≥ 64. -/
set_option autoImplicit false
noncomputable section
namespace SuperSauer.LogGain
variable {r t : ℕ} {q L x a s : ℝ}

structure Range (r t : ℕ) (q L : ℝ) : Prop where
  cutoff : 64 ≤ t
  rank : (2:ℕ)^(16*t) ≤ r+1
  rate : q = t/((r:ℝ)+1)
  scale : L = 4096

def growth (t : ℕ) := (2:ℝ)^t

theorem quartic (ht : 64 ≤ t) : (t:ℝ)^4 ≤ growth t := by
  unfold growth
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have hn : (64:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.cast_succ,pow_succ (2:ℝ) n]
    calc
      _ ≤ ((9/8:ℝ)*(n:ℝ))^4 := by gcongr; linarith
      _ = (9/8:ℝ)^4*(n:ℝ)^4 := mul_pow _ _ _
      _ ≤ 2*(2:ℝ)^n := mul_le_mul (by norm_num) ih (by positivity) (by norm_num)
      _ = _ := mul_comm _ _

theorem growth_big (ht : 64 ≤ t) : 24576 ≤ growth t := by
  exact le_trans (by norm_num : (24576:ℝ) ≤ 2^64) (pow_le_pow_right₀ (by norm_num) ht)

theorem boost_eq (t : ℕ) : (boost t:ℝ) = growth t^3 := by
  unfold boost growth
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.mul_comm, pow_mul]

theorem boost_pos (t : ℕ) : (0:ℝ) < boost t := by unfold boost; positivity

theorem deg_scale (ht : 2 ≤ t) : 4*(degreeBound t:ℝ) = (boost t:ℝ)*t := by
  exact_mod_cast (degree_spec ht).2

namespace Range
theorem two (g : Range r t q L) : 2 ≤ t := le_trans (by decide) g.cutoff
theorem tpos (g : Range r t q L) : 0 < (t:ℝ) := by
  have := g.two
  exact_mod_cast (show 0 < t by omega)
theorem tone (g : Range r t q L) : (1:ℝ) ≤ t := by
  exact_mod_cast (show 1 ≤ t by have := g.two; omega)
theorem bigL (g : Range r t q L) : 2048 ≤ L := by rw [g.scale]; norm_num
theorem size (g : Range r t q L) : (growth t)^16 ≤ (r:ℝ)+1 := by
  unfold growth
  rw [← pow_mul,Nat.mul_comm]
  exact_mod_cast g.rank
theorem gpow (g : Range r t q L) {b : ℕ} (hb : b ≤ 4) :
    (t:ℝ)^b ≤ growth t :=
  (pow_le_pow_right₀ g.tone hb).trans (quartic g.cutoff)
theorem big (g : Range r t q L) : (t:ℝ) ≤ (r:ℝ)+1 := by
  have ht := growth_big g.cutoff
  simpa only [pow_one] using (g.gpow (by decide : 1 ≤ 4)).trans
    ((le_self_pow₀ (by linarith : 1 ≤ growth t) (by decide : 16 ≠ 0)).trans g.size)
theorem qpos (g : Range r t q L) : 0 < q := by rw [g.rate]; have := g.tpos; positivity
theorem qle (g : Range r t q L) : q ≤ 1 := by
  rw [g.rate,div_le_iff₀ (by positivity),one_mul]
  exact g.big

end Range
end SuperSauer.LogGain
