import LogLoss
import ChooseLog
import LogReduce

/- The logarithmic term with its limiting coefficient. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {d n r t : ℕ} {q L p : ℝ}

open Real

theorem factor_log {c : ℝ} (hc : 0 < c) (hupper : c < 15/1024)
    (g : Range r t q L) (hl : log ((r:ℝ)+1) / log 2 ≤ 16*((t:ℝ)+1))
    (ht : 8 ≤ (15/64 - 16*c)*t) :
    factor r t L (required r t (15/64-16*c)) ≤
      (r:ℝ)+1-c*(log ((r:ℝ)+1) / log 2) := by
  let δ := 15/64-16*c
  have hd : 0 < δ := by unfold δ;linarith
  have e : required r t δ * ((r:ℝ)+1) = (1/2-δ)*t :=
    div_mul_cancel₀ _ (by positivity)
  have he : required r t δ * ((r:ℝ)+1) ≤ t := by
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  apply (factor_loss g he).trans
  rw [e]
  unfold δ
  linarith only [mul_le_mul_of_nonneg_left hl hc.le,hupper,ht]

/-- Theorem 1 of the logarithmic supplement, asymptotic assertion. -/
theorem logarithmic_saving :
    ∀ c : ℝ, 0 < c → c < 15/1024 → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ (n : ℕ) (F M : Family (Fin n)), Uniform (r+1) F → MaximalSize F M →
      ∃ C : Family (Fin n), Uniform r C ∧ Covers F C ∧
        (C.card:ℝ) ≤ ((r:ℝ)+1-c*(log ((r:ℝ)+1) / log 2)) * M.card := by
  intro c hc hupper
  let δ := 15/64-16*c
  have hd : 0 < δ := by unfold δ;linarith
  have hs : δ ≤ 1/2 := by unfold δ;linarith
  obtain ⟨m,hm⟩ := enough_density hd hs
  obtain ⟨z,hz⟩ := exists_nat_gt (8/δ)
  let m' := 64+m+z
  refine ⟨2^(16*m'),?_⟩
  intro r hr n F M hf hm'
  obtain ⟨t,ht,g,hl⟩ := choose_log m' r (by unfold m'; omega) (hr.trans (Nat.le_succ r))
  have hz' : 8 ≤ δ*t := by
    rw [mul_comm δ,← div_le_iff₀ hd]
    exact hz.le.trans (by exact_mod_cast (show z ≤ t by unfold m' at ht;omega))
  have cap := hm t r (by unfold m' at ht;omega) g.fifth n
  obtain ⟨C,u,cov,b⟩ := cover_of_cap g (required_nonneg hs r t) cap F M hf hm'
  exact ⟨C,u,cov,b.trans
    (mul_le_mul_of_nonneg_right (factor_log hc hupper g hl hz') (by positivity))⟩

end SuperSauer.LogGain
