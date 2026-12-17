import Restore
import Joint
import Budget

/- Choosing the deletion by relabelling a family with a local cap. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable {R P Y Z R' P' : Family α}

variable [Fintype α] {G H : Family α} {p : ℝ}

theorem mean_missed (g : Regime r t q L) (hf : Uniform (r+1) M) (pack : Packed M)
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
      have bound := hc.joint_le g (hb X hx) sub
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

omit [Fintype α] in
theorem no_high (hf : Uniform (r+1) M) (pack : Packed M)
    (hc : Cap r t G) (hb : Uniform (r+1) H) (out : ∀ X ∈ H, X ∉ M)
    (many : ∀ X ∈ H, t < (contacts M X).card) (σ : Equiv.Perm α) (S : Family α) :
    missed r M H (labels G σ S) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro X hx
  obtain ⟨hX,allh⟩ := mem_filter.mp hx
  have sub : basePart r M X ⊆ X.powersetCard r := inter_subset_left
  have mark : ∀ D ∈ basePart r M X, D.map σ.toEmbedding ∈ G :=
    fun _ hd => (mem_filter.mp (allh hd)).2
  have h := hc.local_size σ (hb X hX) sub mark
  have hi := many X hX
  rw [basePart_size hf pack (hb X hX) (out X hX)] at h
  omega

theorem deletion_mean (hu : Uniform r G)
    (hd : p * (Nat.choose (Fintype.card α) r:ℝ) ≤ G.card)
    (hf : Uniform (r+1) M) (hp : Packed M)
    (sub : R ⊆ base r M) (hp0 : 0 ≤ p)
    (rb : (R.card:ℝ) ≤ 96*(t:ℝ)^2*Real.sqrt (r+1)*M.card) :
    p * (((r:ℝ)+1)*M.card - 96*(t:ℝ)^2*Real.sqrt (r+1)*M.card) ≤
      ∑ σ : Equiv.Perm α, chance σ * ((labels G σ (base r M \ R)).card:ℝ) := by
  let S := base r M \ R
  have h : (S.card:ℝ) + R.card = ((r:ℝ)+1)*M.card :=
    by exact_mod_cast (card_sdiff_add_card_eq_card sub).trans (base_size hf hp)
  rw [← single_sum]
  calc
    _ ≤ p*(S.card:ℝ) := mul_le_mul_of_nonneg_left (by linarith only [h,rb]) hp0
    _ = ∑ _ ∈ S, p := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨_,_,_,ha⟩ := mem_base.mp (mem_sdiff.mp hA).1
      exact marginal hu ha hd

theorem min_le_mean {β : Type*} (I : Finset β) (w cost : β → ℝ)
    (hn : I.Nonempty) (hw : ∀ i ∈ I, 0 ≤ w i) (tot : ∑ i ∈ I, w i = 1) :
    ∃ i ∈ I, cost i ≤ ∑ j ∈ I, w j * cost j := by
  obtain ⟨i,hi,lo⟩ := exists_min_image I cost hn
  refine ⟨i,hi,?_⟩
  calc
    _ = (∑ j ∈ I, w j) * cost i := by rw [tot,one_mul]
    _ = ∑ j ∈ I, w j * cost i := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (lo j hj) (hw j hj)

def factor (r t : ℕ) (L p : ℝ) :=
  ((r:ℝ)+1) + 2 + 64*(t:ℝ)^2/L - p/2 * (((r:ℝ)+1) - 96*(t:ℝ)^2*Real.sqrt (r+1))

theorem deletion_choice (g : Regime r t q L)
    (hu : Uniform r G) (hd : p * (Nat.choose (Fintype.card α) r:ℝ) ≤ G.card)
    (hc : Cap r t G) (hp0 : 0 ≤ p)
    (hf : Uniform (r+1) M) (hp : Packed M) (sub : R ⊆ base r M)
    (rb : (R.card:ℝ) ≤ 96*(t:ℝ)^2*Real.sqrt (r+1)*M.card)
    (pb : (P.card:ℝ) ≤ 64*(t:ℝ)^2*M.card/L)
    (hy : Uniform (r+1) Y) (oy : ∀ X ∈ Y, X ∉ M) (wy : weight M Y q ≤ M.card)
    (hh : Uniform (r+1) H) (oh : ∀ X ∈ H, X ∉ M) (wh : ∀ X ∈ H, t < (contacts M X).card) :
    ∃ Z ⊆ base r M \ R,
      ((r:ℝ)+1)*M.card + P.card - Z.card + ((M.card:ℝ) + (Z.card:ℝ)/2) +
        (missed r M Y Z).card + (missed r M H Z).card ≤ factor r t L p * M.card := by
  let S := base r M \ R
  let f (σ : Equiv.Perm α) := ((missed r M Y (labels G σ S)).card:ℝ)
  let v (σ : Equiv.Perm α) := ((labels G σ S).card:ℝ)
  let cost (σ : Equiv.Perm α) := f σ - v σ / 2
  obtain ⟨σ,_,hcst⟩ := min_le_mean univ chance cost univ_nonempty
    (fun σ _ => chance_nn σ) (chance_one α)
  have ey : (∑ σ : Equiv.Perm α, chance σ * f σ) ≤ M.card :=
    (mean_missed g hf hp hc hy oy S).trans wy
  have z := deletion_mean hu hd hf hp sub hp0 rb
  have goal := rounding (k:=(r:ℝ)+1) z pb ey
  refine ⟨labels G σ S,filter_subset _ _,?_⟩
  rw [no_high hf hp hc hh oh wh,card_empty,Nat.cast_zero,add_zero]
  have divsum (a : Equiv.Perm α → ℝ) :
      (∑ ψ, a ψ / 2) = (∑ ψ, a ψ) / 2 := by
    simp only [div_eq_mul_inv, sum_mul]
  simp only [cost,mul_sub,← mul_div_assoc,sum_sub_distrib,divsum] at hcst
  unfold factor
  dsimp only [v,f,S] at hcst goal ⊢
  simp only [div_eq_mul_inv] at hcst goal ⊢
  linarith only [hcst,goal]

end SuperSauer
