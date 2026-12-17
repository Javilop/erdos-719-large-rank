import Truncate
import Mathlib.Analysis.Real.Sqrt

/- Both budgets in Lemma 4, including the cost of truncation. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable {R P Y Z R' P' : Family α}

theorem levels_bound (r t : ℕ) :
    (levels r t:ℝ) ≤ 2*t*Real.sqrt (r+1) := by
  let n := Nat.log 2 (r+1)
  have he : (n+1)^2 ≤ 4*(r+1) := le_trans (dyadic_log_bound n)
    (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega)))
  have he' : ((n:ℝ)+1)^2 ≤ 4*((r:ℝ)+1) := by exact_mod_cast he
  have hh : (n:ℝ)+1 ≤ 2*Real.sqrt (r+1) := by
    nlinarith [Real.sqrt_nonneg ((r:ℝ)+1),Real.sq_sqrt (show (0:ℝ) ≤ r+1 by positivity)]
  have t' : ((t-1:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 1
  unfold levels
  rw [Nat.cast_mul,Nat.cast_succ,mul_right_comm (2:ℝ)]
  apply mul_le_mul hh t' (by positivity) (by positivity)

theorem reduce_all (g : Regime r t q L) (maxi : MaximalSize F M) (hm : 0 < M.card)
    (hB : Light r t M B) (hF : B ⊆ F) :
    ∃ Y R P : Family α, Peel r M B Y R P ∧ weight M Y q < M.card ∧
       (R.card:ℝ) ≤ 96*(t:ℝ)^2*Real.sqrt (r+1)*M.card ∧
       (P.card:ℝ) ≤ 64*(t:ℝ)^2*M.card/L := by
  obtain ⟨A,R₀,P₀,pe,sm,rb,pb⟩ := hB.truncate g maxi hm hF
  have high := sm.trans_le (mul_le_mul_of_nonneg_right (levels_large r t)
    (show (0:ℝ) ≤ M.card by positivity))
  obtain ⟨Y,R,P,pe',sm',rb',pb'⟩ := dyadic g maxi hm _ (hB.sub pe.sub) (pe.sub.trans hF) high
  refine ⟨Y,_,_,pe.merge pe',sm',?_,?_⟩
  · have u : ((R₀ ∪ R).card:ℝ) ≤ (R₀.card:ℝ)+R.card := by exact_mod_cast card_union_le _ _
    have hl := rb'.trans (mul_le_mul_of_nonneg_right (levels_bound r t) (by positivity))
    have hr : 1 ≤ Real.sqrt ((r:ℝ)+1) := by
      rw [Real.one_le_sqrt]; simp
    have hh := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 32*(t:ℝ)^2*M.card by positivity)
    linarith only [u,rb,hl,hh]
  · have u : ((P₀ ∪ P).card:ℝ) ≤ (P₀.card:ℝ)+P.card := by exact_mod_cast card_union_le _ _
    have hl : 0 < L := by linarith [g.bigL]
    have hn : ((t-1:ℕ):ℝ) = (t:ℝ)-1 := by rw [Nat.cast_sub (by have := g.two;omega),Nat.cast_one]
    have tl : tail t 0 - tail t (levels r t) ≤ 2*((t:ℝ)-1) := by
      rw [tail_zero,hn]
      linarith only [tail_nonneg g.two (levels r t)]
    have cost := pb'.trans (mul_le_mul_of_nonneg_left tl (by positivity))
    apply (u.trans (add_le_add pb cost)).trans
    field_simp
    nlinarith [g.tpos]

end SuperSauer
