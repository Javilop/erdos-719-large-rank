import LogJoint

/- Expected cost of restoring private, low-contact and high-contact members. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

variable {R P Y Z : Family α} [Fintype α] {G H : Family α} {p : ℝ}

theorem deletion_mean (hu : Uniform r G)
    (hd : p * (Nat.choose (Fintype.card α) r:ℝ) ≤ G.card)
    (hf : Uniform (r+1) M) (hp : Packed M)
    (sub : R ⊆ base r M) (hp0 : 0 ≤ p)
    (rb : (R.card:ℝ) ≤ 192*boost t*(t:ℝ)^2*Real.sqrt (r+1)*M.card) :
    p * (((r:ℝ)+1)*M.card - 192*boost t*(t:ℝ)^2*Real.sqrt (r+1)*M.card) ≤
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

def factor (r t : ℕ) (L p : ℝ) :=
  ((r:ℝ)+1) + 2 + 64*(t:ℝ)/L - p/2 * (((r:ℝ)+1) - 192*boost t*(t:ℝ)^2*Real.sqrt (r+1))

theorem deletion_choice (g : Range r t q L)
    (hu : Uniform r G) (hd : p * (Nat.choose (Fintype.card α) r:ℝ) ≤ G.card)
    (hc : Cap r t G) (hp0 : 0 ≤ p)
    (hf : Uniform (r+1) M) (hp : Packed M) (sub : R ⊆ base r M)
    (rb : (R.card:ℝ) ≤ 192*boost t*(t:ℝ)^2*Real.sqrt (r+1)*M.card)
    (pb : (P.card:ℝ) ≤ 64*(t:ℝ)*M.card/L)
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

end SuperSauer.LogGain
