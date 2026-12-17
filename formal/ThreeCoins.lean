import Experiment

/- A triangle whose three centre sets are pairwise disjoint needs
three disjoint sets of coins. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {M B H : Finset α} {N E R : α → Finset α}
    {s : ℝ} {p : α → ℝ} {a b c : α} {D t : ℕ}

def val (N : α → Finset α) (s : ℝ) (p : α → ℝ) (b : α) := s^(N b).card * p b

theorem mean_triple (s : ℝ) (p : α → ℝ) (out : ∀ b ∈ B, b ∉ M)
    (sub : ∀ b ∈ B, N b ⊆ M) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hab : Disjoint (N a) (N b)) (hac : Disjoint (N a) (N c))
    (hbc : Disjoint (N b) (N c)) :
    (∑ T ∈ (M ∪ B).powerset, mass (coins M s p) (M ∪ B) T *
      (if a ∈ selected B N T ∧ b ∈ selected B N T ∧ c ∈ selected B N T then 1 else 0)) =
      val N s p a * val N s p b * val N s p c := by
  let U := N a ∪ (N b ∪ N c)
  let W := insert a (insert b (insert c U))
  have hu : U ⊆ M := union_subset (sub a ha) (union_subset (sub b hb) (sub c hc))
  have hw : W ⊆ M ∪ B :=
    insert_subset (mem_union_right _ ha) (insert_subset (mem_union_right _ hb)
      (insert_subset (mem_union_right _ hc) (hu.trans subset_union_left)))
  have he (T : Finset α) :
      (a ∈ selected B N T ∧ b ∈ selected B N T ∧ c ∈ selected B N T) ↔ W ⊆ T := by
    simp only [selected,mem_filter,ha,hb,hc,true_and,W,U,insert_subset_iff,union_subset_iff]
    tauto
  have ea : a ∉ insert b (insert c U) := by
    simp only [mem_insert,ab,ac,false_or]; exact fun h => out _ ha (hu h)
  have eb : b ∉ insert c U := by
    simp only [mem_insert,bc,false_or]; exact fun h => out _ hb (hu h)
  have ec : c ∉ U := fun h => out _ hc (hu h)
  have len : U.card = (N a).card + ((N b).card + (N c).card) := by
    unfold U
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hab,hac⟩),
        card_union_of_disjoint hbc]
  simp_rw [he]
  rw [cylinder _ hw,prod_insert ea,prod_insert eb,prod_insert ec,coins_const s p hu,
      show coins M s p a = p a by simp [coins,out a ha],
      show coins M s p b = p b by simp [coins,out b hb],
      show coins M s p c = p c by simp [coins,out c hc],len,pow_add,pow_add]
  unfold val
  ring

end SuperSauer.LogGain
