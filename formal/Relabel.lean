import Permute
import Rates

/- Double counting simultaneous face events. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable {R P Y Z R' P' : Family α}

variable [Fintype α] {G J : Family α}

def chance (_ : Equiv.Perm α) : ℝ := (Fintype.card (Equiv.Perm α) : ℝ)⁻¹

theorem chance_nn (σ : Equiv.Perm α) : 0 ≤ chance σ := by
  unfold chance
  positivity

theorem chance_one (α : Type*) [Fintype α] [DecidableEq α] :
    ∑ σ : Equiv.Perm α, chance σ = 1 := by
  have hp : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by positivity
  simp [chance,hp]

def joint (G J : Family α) :=
  ∑ σ : Equiv.Perm α, chance σ * (if ∀ A ∈ J, A.map σ.toEmbedding ∈ G then 1 else 0)

theorem joint_nonneg (G J : Family α) : 0 ≤ joint G J := by
  refine sum_nonneg (fun σ _ => mul_nonneg (chance_nn _) ?_)
  split <;> norm_num

theorem joint_zero (G : Family α) : joint G ∅ = 1 := by
  simpa [joint] using chance_one α

theorem joint_eq (G : Family α) (ρ : Equiv.Perm α)
    (hc : A.map ρ.toEmbedding = C) (hf : ∀ D ∈ J, D.map ρ.toEmbedding = D) :
    joint G (insert A J) = joint G (insert C J) := by
  unfold joint
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
  apply sum_congr rfl
  intro σ _
  have act (D : Finset α) :
      D.map ((Equiv.mulRight ρ) σ).toEmbedding =
        (D.map ρ.toEmbedding).map σ.toEmbedding := by rw [map_map];rfl
  have j : (∀ D ∈ J, D.map ((Equiv.mulRight ρ) σ).toEmbedding ∈ G) ↔
      (∀ D ∈ J, D.map σ.toEmbedding ∈ G) :=
    forall_congr' fun D => forall_congr' fun hd => by rw [act,hf D hd]
  simp only [forall_mem_insert, j, act A,hc,chance]

theorem joint_sum (G J K : Family α) :
    (∑ A ∈ K, joint G (insert A J)) =
    ∑ σ : Equiv.Perm α, chance σ * (if ∀ D ∈ J, D.map σ.toEmbedding ∈ G
        then ((labels G σ K).card : ℝ) else 0) := by
  simp only [joint]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← mul_sum]
  by_cases yes : ∀ D ∈ J, D.map σ.toEmbedding ∈ G
  · rw [if_pos yes]
    have iff (A : Finset α) : (∀ D ∈ insert A J, D.map σ.toEmbedding ∈ G) ↔ A.map σ.toEmbedding ∈ G :=
      by rw [forall_mem_insert]; exact and_iff_left yes
    simp only [iff,sum_boole,labels]
  · simp [yes]

theorem single_sum (G K : Family α) :
    (∑ A ∈ K, joint G {A}) =
    ∑ σ : Equiv.Perm α, chance σ * ((labels G σ K).card:ℝ) := by
  simpa using joint_sum G ∅ K

theorem all_labels (G : Family α) (hu : Uniform r G) (σ : Equiv.Perm α) :
    (labels G σ (univ.powersetCard r)).card = G.card := by
  have eq : univ.map σ.toEmbedding = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_map])
  rw [labels_size,eq,inter_eq_right.mpr]
  exact fun A h => mem_powersetCard.mpr ⟨subset_univ _,hu A h⟩

theorem marginal (hu : Uniform r G) (ha : A.card = r)
    {p : ℝ} (hd : p * (Nat.choose (Fintype.card α) r:ℝ) ≤ G.card) :
    p ≤ joint G {A} := by
  let K := (univ : Finset α).powersetCard r
  have hK : 0 < K.card := card_pos.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,ha⟩⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < K.card by exact_mod_cast hK)
  calc
    _ ≤ (G.card : ℝ) := by simpa [K,card_powersetCard] using hd
    _ = ∑ σ : Equiv.Perm α, chance σ * ((labels G σ K).card:ℝ) := by
      simp only [K,all_labels G hu,← sum_mul,chance_one,one_mul]
    _ = ∑ C ∈ K, joint G {C} := (single_sum G K).symm
    _ = ∑ _ ∈ K, joint G {A} := by
      refine sum_congr rfl fun C hC => ?_
      obtain ⟨ρ,hρ⟩ := move_face ((mem_powersetCard.mp hC).2.trans ha.symm)
      exact joint_eq (J:=∅) G ρ hρ (by simp)
    _ = _ := by simp [mul_comm]

end SuperSauer
