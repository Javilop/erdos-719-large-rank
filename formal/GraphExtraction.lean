import Improve

/- Abstract sampling result for the contact experiment. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {M B H : Finset α} {N E R : α → Finset α}
    {s : ℝ} {p : α → ℝ} {a b c : α} {D t : ℕ}

theorem graph_extraction (M B : Finset α) (N R E : α → Finset α) (s : ℝ) (p : α → ℝ)
    (ht : 2 ≤ t) (out : ∀ b ∈ B, b ∉ M) (sub : ∀ b ∈ B, N b ⊆ M)
    (hr : ∀ b ∈ B, R b ⊆ B.erase b) (ok : Clean B N E)
    (hm : 0 < M.card) (hs : 0 < s) (hs' : s ≤ 1) (hp : ∀ b ∈ B, p b ∈ Set.Icc (0:ℝ) 1)
    (normal : (∑ b ∈ B, val N s p b) = (boost t:ℝ) * (s * M.card))
    (lost : ∀ a ∈ B, (∑ b ∈ R a, cond N s p a b) ≤ 1/16)
    (degree : ∀ a ∈ B, (∑ b ∈ E a, val N s p b) ≤ (degreeBound t:ℝ)/4)
    (tri : ∀ a ∈ B,
      (∑ b ∈ E a, val N s p b * ∑ c ∈ E a ∩ E b, val N s p c) ≤ 1/16) :
    ∃ S ⊆ M, ∃ I ⊆ B, S.card < I.card ∧ (∀ b ∈ I, N b ⊆ S) ∧
        ∀ b ∈ I, ∀ c ∈ I, c ∉ R b ∧ c ∉ E b := by
  let V (T : Finset α) := prune (selected B N T) R E (degreeBound t)
  have hw : ∀ T ∈ (M ∪ B).powerset, 0 ≤ mass (coins M s p) (M ∪ B) T := by
    refine fun T h => mass_pos ?_ (mem_powerset.mp h)
    intro i hi
    by_cases h : i ∈ M
    · simpa only [coins, if_pos h] using (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs.le,hs'⟩)
    · rw [coins, if_neg h]
      exact hp i ((mem_union.mp hi).resolve_left h)
  have vs (T : Finset α) : V T ⊆ B :=
    (filter_subset _ (selected B N T)).trans (filter_subset _ _)
  have hd : 0 < degreeBound t := by
    have := (degree_spec ht).1
    have h : 0 < t := by omega
    exact lt_of_lt_of_le (by positivity) this
  refine improve sub hw ht ok hm hs ?_
  rw [← mean_card M B s p V vs,← normal,mul_sum]
  exact sum_le_sum fun a ha =>
    survive_col out sub hw ha (hr a ha) ok hd (mul_nonneg (pow_nonneg hs.le _) (hp a ha).1)
      (lost a ha) (degree a ha) (tri a ha)

end SuperSauer.LogGain
