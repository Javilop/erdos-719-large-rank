import Short

/- Every subfamily on the auxiliary ground set admits a locally capped
subfamily of the same relative size. This permits iterative selection. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
  {r h : ℕ} {ε : ℝ} {d : K} {B : Family I}

def Rich (I : Type*) [DecidableEq I] (r t : ℕ) (p : ℝ) :=
  ∀ B : Family I, Uniform r B →
    ∃ G ⊆ B, Cap r t G ∧ p * B.card ≤ (G.card:ℝ)

theorem affine_rich (hd : ∀ a : K, a^2 ≠ d)
    (he : 0 ≤ ε) (rank : 1 / ((Fintype.card K:ℝ)-1) ≤ ε)
    (outside : (Fintype.card I:ℝ) / (Fintype.card K:ℝ)^3 ≤ ε)
    (ht : (r:ℝ) / Fintype.card K < h)
    (tail : (r:ℝ) / Fintype.card K ≤ ε * (h - (r:ℝ)/Fintype.card K)^2) :
    Rich I r (2*h) ((1-3*ε) / Fintype.card K) := by
  intro B size
  let V := Fin r → K
  have hv : Fintype.card V = Fintype.card K ^ r := by simp [V]
  have ok (A : Finset I) (ha : A ∈ B) :
      1-ε ≤ pr (fun X : I → V => Bij K A X) := by
    have hc := (pr_singular (size A ha) hv).trans rank
    rw [pr_not (fun X : I → V => Bij K A X)] at hc
    linarith
  obtain ⟨X,B₁,s₁,x,g₁⟩ := retain B (fun A (X : I → V) => Bij K A X) ok
  have clear (A : Finset I) (ha : A ∈ B₁) :
      1-ε ≤ pr (fun Y : I → W K => Clear A X Y) := by
    have hc := (pr_unclear (x A ha)).trans outside
    rw [pr_not (fun Y : I → W K => Clear A X Y)] at hc
    linarith
  obtain ⟨Y,B₂,s₂,y,g₂⟩ := retain B₁ (fun A (Y : I → W K) => Clear A X Y) clear
  obtain ⟨a,B₃,s₃,z,g₃⟩ := retain B₂ (fun A => Short K X A h)
    (fun A ha => short_many (x A (s₂ ha)) (size A (s₁ (s₂ ha))) ht tail)
  obtain ⟨w,G,s₄,gg,g₄⟩ := retain B₃ (fun A w => Good X Y a h d w A)
    (fun A ha => level_many d (x A (s₂ (s₃ ha))) (y A (s₃ ha)) (z A ha))
  refine ⟨G, s₄.trans (s₃.trans (s₂.trans s₁)),cap_of_good hd gg,?_⟩
  have hb₁ : (B₁.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card s₁
  have hb₂ : (B₂.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card (s₂.trans s₁)
  have bound : (1-3*ε)*B.card ≤ (B₃.card:ℝ) := by
    linarith only [g₁,g₂,g₃,mul_le_mul_of_nonneg_left hb₁ he,mul_le_mul_of_nonneg_left hb₂ he]
  apply le_trans _ g₄
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right bound (by positivity)

end SuperSauer.AffineCap
