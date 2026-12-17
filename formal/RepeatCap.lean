import Rich

/- Select capped pieces successively from the uncovered sets. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {I : Type*} [DecidableEq I] {G H : Family I} {r b t u : ℕ} {p ρ : ℝ}

theorem cap_add (cg : Cap r b G) (ch : Cap r t H) : Cap r (b+t) (G ∪ H) := by
  intro X hx
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add (cg X hx) (ch X hx))

theorem cap_mono (cg : Cap r b G) (h : b ≤ t) : Cap r t G :=
  fun X hx => (cg X hx).trans h

theorem rich_many (rich : Rich I r b p) (hp : 0 ≤ p) (B : Family I) (hB : Uniform r B)
    (ρ : ℝ) (u : ℕ) :
    ∃ G ⊆ B, Cap r (b*u) G ∧
      (ρ*B.card ≤ (G.card:ℝ) ∨ (u:ℝ)*p*(1-ρ)*B.card ≤ (G.card:ℝ)) := by
  induction u with
  | zero =>
    exact ⟨∅,empty_subset _,fun _ _ => by simp,Or.inr (by simp)⟩
  | succ u ih =>
    obtain ⟨G,sub,cg,lo⟩ := ih
    rw [Nat.mul_succ]
    by_cases done : ρ*B.card ≤ (G.card:ℝ)
    · exact ⟨G,sub,cap_mono cg (by omega),Or.inl done⟩
    obtain ⟨H,hs,ch,add⟩ := rich (B \ G)
      (fun X hx => hB X (mem_sdiff.mp hx).1)
    have dis : Disjoint G H := disjoint_left.mpr
      fun _ hg hh => (mem_sdiff.mp (hs hh)).2 hg
    refine ⟨G ∪ H,union_subset sub (hs.trans sdiff_subset),cap_add cg ch,Or.inr ?_⟩
    have low : (1-ρ)*B.card ≤ ((B \ G).card:ℝ) := by
      have eq : ((B \ G).card:ℝ) + G.card = B.card :=
        by exact_mod_cast card_sdiff_add_card_eq_card sub
      linarith
    rw [card_union_of_disjoint dis,Nat.cast_succ,Nat.cast_add]
    linarith only [lo.resolve_left done, (mul_le_mul_of_nonneg_left low hp).trans add]

theorem rich_dense {N : ℕ} (rich : Rich (Fin N) r b p) (hp : 0 ≤ p)
    (size : b*u ≤ t) (target : ρ ≤ (u:ℝ)*p*(1-ρ)) :
    DenseCap r t N ρ := by
  let B := (univ : Finset (Fin N)).powersetCard r
  have hB : Uniform r B := fun _ h => (mem_powersetCard.mp h).2
  obtain ⟨G,sub,cg,lo⟩ := rich_many rich hp B hB ρ u
  refine ⟨G,fun A ha => hB A (sub ha),cap_mono cg size,?_⟩
  have d : ρ*B.card ≤ (G.card:ℝ) :=
    lo.elim id fun h => (mul_le_mul_of_nonneg_right target (by positivity)).trans h
  simpa [B,card_powersetCard] using d

end SuperSauer.AffineCap
