import LogRange
import CapCost

/- Choosing the deletion by relabelling a family with a local cap. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable {R P Y Z R' P' : Family α}

variable [Fintype α] {G H : Family α} {p : ℝ}

variable {J : Family α}

theorem joint_le (hc : Cap r t G) (g : Range r t q L)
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

theorem mean_missed (g : Range r t q L) (hf : Uniform (r+1) M) (pack : Packed M)
    (hc : Cap r t G) (hb : Uniform (r+1) B) (out : ∀ X ∈ B, X ∉ M) (S : Family α) :
    (∑ σ : Equiv.Perm α, chance σ * ((missed r M B (labels G σ S)).card:ℝ)) ≤
      weight M B q := by
  calc
    _ = ∑ σ : Equiv.Perm α, ∑ X ∈ B, chance σ *
        (if basePart r M X ⊆ labels G σ S then 1 else 0) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [← mul_sum,sum_boole]; rfl
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro X hx
      have sub : basePart r M X ⊆ X.powersetCard r := inter_subset_left
      have bound := joint_le hc g (hb X hx) sub
      rw [basePart_size hf pack (hb X hx) (out X hx)] at bound
      apply le_trans _ bound
      apply sum_le_sum
      intro σ _
      apply mul_le_mul_of_nonneg_left _ (chance_nn _)
      by_cases good : basePart r M X ⊆ labels G σ S
      · have mark : ∀ D ∈ basePart r M X, D.map σ.toEmbedding ∈ G :=
          fun _ hd => (mem_filter.mp (good hd)).2
        rw [if_pos mark,if_pos good]
      · rw [if_neg good]
        split <;> norm_num

end SuperSauer.LogGain
