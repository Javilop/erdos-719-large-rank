import Survival

/- Lemma 4, extraction from a sample with few bad pairs and triangles. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {M B H : Finset α} {N E R : α → Finset α}
    {s : ℝ} {p : α → ℝ} {a b c : α} {D t : ℕ}

theorem mean_card (M B : Finset α) (s : ℝ) (p : α → ℝ)
    (V : Finset α → Finset α) (sub : ∀ T, V T ⊆ B) :
    (∑ b ∈ B, sample M B s p (fun T => mark (V T) b)) =
      sample M B s p (fun T => ((V T).card : ℝ)) := by
  unfold sample mark
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_sum,sum_boole,show B.filter (· ∈ V T) = V T by
    ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => sub T h)]

theorem improve (sub : ∀ b ∈ B, N b ⊆ M) (hw : ∀ T ∈ (M ∪ B).powerset, 0 ≤ mass (coins M s p) (M ∪ B) T)
    (ht : 2 ≤ t) (ok : Clean B N E) (hm : 0 < M.card) (hs : 0 < s)
    (hi : 5/8*((boost t:ℝ)*(s*M.card)) ≤ sample M B s p
      (fun T => ((prune (selected B N T) R E (degreeBound t)).card : ℝ))) :
    ∃ S ⊆ M, ∃ I ⊆ B, S.card < I.card ∧ (∀ b ∈ I, N b ⊆ S) ∧
        ∀ b ∈ I, ∀ c ∈ I, c ∉ R b ∧ c ∉ E b := by
  by_contra denial
  have ub (T : Finset α) :
      2*((prune (selected B N T) R E (degreeBound t)).card : ℝ) ≤
        (boost t:ℝ)*(M ∩ T).card := by
    obtain ⟨I,hh,le,hc⟩ := sparse R (show selected B N T ⊆ B from filter_subset _ _) ok ht
    have hc' : I.card ≤ (M ∩ T).card := by
      by_contra! h
      refine denial ⟨M ∩ T,inter_subset_left,I,hh.trans (filter_subset _ _),h,?_,hc⟩
      intro b hb
      exact subset_inter (sub b (mem_filter.mp (hh hb)).1)
        (insert_subset_iff.mp (mem_filter.mp (hh hb)).2).2
    exact_mod_cast le.trans (Nat.mul_le_mul_left _ hc')
  have upper : 2*sample M B s p
      (fun T => ((prune (selected B N T) R E (degreeBound t)).card : ℝ))
      ≤ (boost t:ℝ)*(s*M.card) := by
    rw [← mean_centres B M s p]
    unfold sample
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun T hT => ?_
    rw [mul_left_comm 2, mul_left_comm (boost t:ℝ)]
    exact mul_le_mul_of_nonneg_left (ub T) (hw T hT)
  have hn : 0 < (boost t:ℝ)*(s*M.card) := by unfold boost; positivity
  linarith only [hi,upper,hn]

end SuperSauer.LogGain
