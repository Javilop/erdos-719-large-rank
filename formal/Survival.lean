import GraphCost
import Mathlib.Tactic.FieldSimp

/- Survival probability without conditioning on a positive-probability event. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {M B H : Finset α} {N E R : α → Finset α}
    {s : ℝ} {p : α → ℝ} {a b c : α} {D t : ℕ}

theorem sample_mono (hw : ∀ T ∈ (M ∪ B).powerset, 0 ≤ mass (coins M s p) (M ∪ B) T)
    {f g : Finset α → ℝ} (h : ∀ T, f T ≤ g T) :
    sample M B s p f ≤ sample M B s p g :=
  sum_le_sum fun T ht => mul_le_mul_of_nonneg_left (h T) (hw T ht)

theorem sample_add (f g : Finset α → ℝ) :
    sample M B s p (fun T => f T + g T) = sample M B s p f + sample M B s p g := by
  unfold sample
  simp only [mul_add,sum_add_distrib]

theorem sample_div (f : Finset α → ℝ) (d : ℝ) :
    sample M B s p (fun T => f T / d) = sample M B s p f / d := by
  unfold sample
  simp only [div_eq_mul_inv, sum_mul, mul_assoc]

theorem survive_col (out : ∀ a ∈ B, a ∉ M) (sub : ∀ a ∈ B, N a ⊆ M)
    (hw : ∀ T ∈ (M ∪ B).powerset, 0 ≤ mass (coins M s p) (M ∪ B) T)
    (ha : a ∈ B) (hr : R a ⊆ B.erase a) (ok : Clean B N E)
    (hd : 0 < D) (nn : 0 ≤ val N s p a)
    (lost : (∑ b ∈ R a, cond N s p a b) ≤ 1/16)
    (degree : (∑ b ∈ E a, val N s p b) ≤ (D:ℝ)/4)
    (tri : (∑ b ∈ E a, val N s p b * ∑ c ∈ E a ∩ E b, val N s p c) ≤ 1/16) :
    5/8 * val N s p a ≤
      sample M B s p (fun T => mark (prune (selected B N T) R E D) a) := by
  have cmp := sample_mono hw
    (f:=fun T => mark (selected B N T) a)
    (g:=fun T => mark (prune (selected B N T) R E D) a +
      countAt (selected B N T) R a + countAt (selected B N T) E a / D +
      triangles (selected B N T) E a) (fun T => deletion _ _ _ a D hd)
  have he : sample M B s p (fun T => mark (selected B N T) a) = val N s p a :=
    mean_hit s p out sub ha
  rw [he,sample_add,sample_add,sample_add,mean_cost s p out sub ha hr,
    sample_div,clean_cost s p out sub ha ok,triangle_cost s p out sub ha ok] at cmp
  have hi : val N s p a * (∑ b ∈ E a, val N s p b) / D ≤ val N s p a / 4 := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left degree nn).trans (le_of_eq (by ring))
  linarith only [cmp,mul_le_mul_of_nonneg_left lost nn,hi,mul_le_mul_of_nonneg_left tri nn]

end SuperSauer.LogGain
