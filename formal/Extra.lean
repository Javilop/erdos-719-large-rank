import Interpolate
import Averages

/- One extra signpost out of the three-dimensional fibre. The coefficient
vector is fixed once the projection and the extra column are fixed. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {K I V : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  {A T U : Finset I} {i j : I} {r h : ℕ} {a : V} {d z : K} {X : I → V} {Y : I → W K}
open scoped Classical
variable [Fintype K] [Fintype I]

theorem pr_extra {j : I} (hj : j ∉ A) (c : ↥A → K) :
    pr (fun Y : I → W K => lin K A Y c = Y j) = 1 / Fintype.card (W K) := by
  let f (Y : I → W K) := Y j - lin K A Y c
  have he (Y : I → W K) : (lin K A Y c = Y j) = (f Y = 0) := by
    unfold f
    rw [sub_eq_zero]
    exact propext eq_comm
  simp_rw [he]
  apply pr_uniform f 0
  intro w
  refine ⟨Equiv.addRight (Pi.single j w),fun Y => ?_⟩
  have fixed : lin K A (Y + Pi.single j w) c = lin K A Y c := by
    simp only [lin_apply,Pi.add_apply]
    apply sum_congr rfl
    intro i _
    have ne : (i:I) ≠ j := by rintro rfl; exact hj i.2
    simp [ne]
  change f (Y + Pi.single j w) = w ↔ f Y = 0
  unfold f
  rw [fixed,Pi.add_apply,Pi.single_eq_same]
  rw [show Y j + w - lin K A Y c = (Y j - lin K A Y c) + w by abel]
  simp

theorem pr_unclear (hX : Bij K A X) :
    pr (fun Y : I → W K => ¬ Clear A X Y) ≤
          (Fintype.card I:ℝ) / (Fintype.card K:ℝ)^3 := by
  let S := (univ : Finset I) \ A
  choose c hc using (fun j => hX.2 (X j))
  let P (j : I) (Y : I → W K) := lin K A Y (c j) = Y j
  have sub (Y : I → W K) (hn : ¬ Clear A X Y) : ∃ j ∈ S, P j Y := by
    unfold Clear at hn
    push Not at hn
    obtain ⟨j,hj,b,hb,hy⟩ := hn
    refine ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,?_⟩
    unfold P
    rw [hX.1 ((hc j).trans hb.symm),hy]
  refine (pr_mono sub).trans ((pr_union S P).trans ?_)
  calc
    _ = ∑ _ ∈ S,(1:ℝ)/Fintype.card (W K) :=
      sum_congr rfl (fun j hj => pr_extra (mem_sdiff.mp hj).2 (c j))
    _ ≤ _ := by
      have card : (Fintype.card (W K):ℝ) = (Fintype.card K:ℝ)^3 := by
        simp only [W,Fintype.card_prod,Nat.cast_mul]
        ring
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,card]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_univ _) (by positivity)

end SuperSauer.AffineCap
