import Relabel

/- Exact exchangeability gives the simultaneous upper bound, without
requiring independently marked faces in different vertex sets. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable {R P Y Z R' P' : Family α}

variable [Fintype α] {G J : Family α}

omit [Fintype α] in
theorem Cap.local_size (hc : Cap r t G) (σ : Equiv.Perm α) (ht : T.card = r+1)
    (hj : J ⊆ T.powersetCard r)
    (hit : ∀ D ∈ J, D.map σ.toEmbedding ∈ G) :
    (labels G σ (T.powersetCard r \ J)).card + J.card ≤ t := by
  let W := labels G σ (T.powersetCard r \ J)
  have sub : W ∪ J ⊆ labels G σ (T.powersetCard r) := by
    intro D hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨hm,hc'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_sdiff.mp hm).1,hc'⟩
    · exact mem_filter.mpr ⟨hj h,hit D h⟩
  have dis : Disjoint W J := disjoint_left.mpr
    (fun {_} h => (mem_sdiff.mp (mem_filter.mp h).1).2)
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,labels_size] at h
  exact h.trans (hc _ (by rw [card_map,ht]))

theorem joint_step (hc : Cap r t G) (ht : T.card = r+1)
    (hj : J ⊆ T.powersetCard r) (ha : A ∈ T.powersetCard r \ J) :
    (((T.powersetCard r \ J).card:ℝ)) * joint G (insert A J) ≤
      ((t-J.card:ℕ):ℝ) * joint G J := by
  let K := T.powersetCard r \ J
  calc
    _ = ∑ _ ∈ K, joint G (insert A J) := by simp [K]
    _ = ∑ C ∈ K, joint G (insert C J) := by
      refine sum_congr rfl fun C hC => ?_
      obtain ⟨ρ,hρ,hfix⟩ := move_inside ht hj ha hC
      exact joint_eq G ρ hρ hfix
    _ ≤ _ := by
      rw [joint_sum]
      unfold joint
      rw [mul_sum]
      refine sum_le_sum fun σ _ => ?_
      by_cases good : ∀ D ∈ J, D.map σ.toEmbedding ∈ G
      · have d : (labels G σ K).card ≤ t-J.card := Nat.le_sub_of_add_le
          (hc.local_size σ ht hj good)
        simp only [if_pos good,mul_one]
        rw [mul_comm _ (chance σ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast d) (chance_nn _)
      · simp [good]

theorem Cap.joint_le (hc : Cap r t G) (g : Regime r t q L)
    (ht : T.card = r+1) (hj : J ⊆ T.powersetCard r) : joint G J ≤ q^J.card := by
  induction J using Finset.induction_on with
  | empty => simp [joint_zero]
  | @insert A J ha ih =>
    obtain ⟨ha',hj'⟩ := insert_subset_iff.mp hj
    have mem : A ∈ T.powersetCard r \ J := mem_sdiff.mpr ⟨ha',ha⟩
    have pos := card_pos.mpr (show (T.powersetCard r \ J).Nonempty from ⟨A,mem⟩)
    have hpos : (0:ℝ) < (T.powersetCard r \ J).card := by exact_mod_cast pos
    have bound : ((t-J.card:ℕ):ℝ) ≤ ((T.powersetCard r \ J).card:ℝ) * q := by
      by_cases lo : J.card ≤ t
      · have eq : ((T.powersetCard r \ J).card:ℝ) + J.card = (r:ℝ)+1 :=
          by exact_mod_cast (card_sdiff_add_card_eq_card hj').trans (face_count ht)
        rw [Nat.cast_sub lo]
        have e : ((r:ℝ)+1)*q = t := by
          rw [g.rate,mul_div_cancel₀ _ (by positivity)]
        nlinarith [congrArg (fun x : ℝ => x*q) eq,
          mul_le_mul_of_nonneg_left g.qle (show 0 ≤ (J.card:ℝ) by positivity)]
      · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge lo).le, Nat.cast_zero]
        exact mul_nonneg hpos.le g.qpos.le
    rw [card_insert_of_notMem ha,pow_succ]
    apply le_of_mul_le_mul_left _ hpos
    exact (joint_step hc ht hj' mem).trans
      ((mul_le_mul bound (ih hj') (joint_nonneg _ _) (mul_nonneg hpos.le g.qpos.le)).trans
        (le_of_eq (by ring)))

end SuperSauer
