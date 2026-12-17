import StrongRange
import AffineDensity

/- Take the integer part of log base two divided by 16. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {d n r t : ℕ} {q L p : ℝ}

open Real

theorem choose_log (m r : ℕ) (hm : 64 ≤ m) (hr : 2^(16*m) ≤ r+1) :
    ∃ t : ℕ, m ≤ t ∧ Range r t ((t:ℝ)/(r+1)) 4096 ∧
      log ((r:ℝ)+1) / log 2 ≤ 16*((t:ℝ)+1) := by
  let j := Nat.log 2 (r+1)
  let t := j/16
  have b : 16*m ≤ j := Nat.le_log_of_pow_le (by decide) hr
  have a : m ≤ t := by unfold t; omega
  have l : 16*t ≤ j := by unfold t; omega
  have u : j+1 ≤ 16*(t+1) := by unfold t; omega
  have lo : 2^(16*t) ≤ r+1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) l).trans (Nat.pow_log_le_self _ (by omega))
  have hi : r+1 ≤ 2^(16*(t+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+1)).le.trans
       (Nat.pow_le_pow_right (by decide) u)
  refine ⟨t,a,⟨hm.trans a,lo,rfl,rfl⟩,?_⟩
  have h : (r:ℝ)+1 ≤ (2:ℝ)^(16*(t+1)) := by exact_mod_cast hi
  rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  apply (log_le_log (by positivity) h).trans
  rw [log_pow]
  push_cast
  exact le_rfl

open SuperSauer.AffineCap
theorem enough_density {δ : ℝ} (hd : 0 < δ) (hsmall : δ ≤ 1/2) :
    ∃ m : ℕ, ∀ t r : ℕ, m ≤ t → t^5 ≤ r → ∀ n : ℕ, DenseCap r t n (required r t δ) := by
  let ε := δ/8
  have he : 0 < ε := by unfold ε; positivity
  have small : ε ≤ 1/16 := by unfold ε; linarith
  obtain ⟨U,hU⟩ := exists_nat_gt (1/ε^3)
  have hp : (0:ℝ) < U := lt_trans (by positivity) hU
  have h : 0 < U := by exact_mod_cast hp
  have hu : 1 ≤ ε^3*U := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hU.le
  obtain ⟨T,hT⟩ := exists_nat_gt (12*(U:ℝ)/ε)
  refine ⟨T+3*U,?_⟩
  intro t r ht hr n
  have lim : 12*(U:ℝ) ≤ ε*t := by
    rw [mul_comm ε,← div_le_iff₀ he]
    exact hT.le.trans (by exact_mod_cast (show T ≤ t by omega))
  have a := affine_all he small h hu lim (by omega) hr n
  rwa [show 8*ε = δ by unfold ε; ring] at a

end SuperSauer.LogGain
