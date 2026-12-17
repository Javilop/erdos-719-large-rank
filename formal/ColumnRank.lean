import Interpolate
import Averages

/- Uniformity at each nonzero coefficient vector and the first moment
of the punctured kernel. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {K I V : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  {A T U : Finset I} {i j : I} {r h : ℕ} {a : V} {d z : K} {X : I → V} {Y : I → W K}
open scoped Classical
variable [Fintype K] [Fintype V] [Fintype I]

omit [Fintype V] [Fintype K] [Fintype I] in
theorem lin_shift (c : ↥A → K) (j : ↥A) (X : I → V) (w : V) :
    lin K A (X + Pi.single j.val w) c = lin K A X c + c j • w := by
  have hh (i : ↥A) :
      c i • (Pi.single j.val w : I → V) i.val = if i = j then c j • w else 0 := by
    by_cases h : i = j
    · simp [h]
    simp [show i.val ≠ j.val from fun he => h (Subtype.ext he),h]
  simp only [lin_apply,Pi.add_apply,smul_add,sum_add_distrib,hh]
  simp

omit [Fintype K] in
theorem pr_kernel (c : ↥A → K) (hc : c ≠ 0) :
    pr (fun X : I → V => lin K A X c = 0) = 1/Fintype.card V := by
  apply pr_uniform (fun X : I → V => lin K A X c) 0
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  intro w
  refine ⟨Equiv.addRight (Pi.single j.val ((c j)⁻¹ • w)),fun X => ?_⟩
  change lin K A (X + Pi.single j.val ((c j)⁻¹ • w)) c = w ↔ _
  rw [lin_shift,smul_inv_smul₀ hj]
  simp

omit [Fintype I] [Field K] [AddCommGroup V] [Module K V] in
theorem coeff_card (ha : A.card = r) (hv : Fintype.card V = Fintype.card K ^ r) :
    Fintype.card (↥A → K) = Fintype.card V := by
  rw [Fintype.card_fun,Fintype.card_coe,ha,hv]

def punctured (K : Type*) [Field K] [Fintype K] (A : Finset I) : Finset (↥A → K) :=
  univ.erase 0

omit [Fintype I] in
theorem singular_cost (ha : A.card = r) (hv : Fintype.card V = Fintype.card K ^ r)
    (X : I → V) :
    ((Fintype.card K:ℝ)-1) * flag (¬Bij K A X) ≤
      ∑ c ∈ punctured K A, flag (lin K A X c = 0) := by
  by_cases h : Bij K A X
  · rw [flag,if_neg (not_not.mpr h),mul_zero]
    exact sum_nonneg fun _ _ => flag_pos _
  have hn : ¬Function.Injective (lin K A X) := by
    intro inj
    have e : (↥A → K) ≃ V := Fintype.equivOfCardEq (coeff_card ha hv)
    exact h ⟨inj,(Finite.injective_iff_surjective_of_equiv e).mp inj⟩
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,ne⟩ := hn
  let c := x-y
  have nz : c ≠ 0 := sub_ne_zero.mpr ne
  have ker : lin K A X c = 0 := by rw [show c=x-y from rfl,map_sub,hxy,sub_self]
  rw [flag,if_pos h,mul_one]
  let S := (univ : Finset K).erase 0
  have hcard : (S.card:ℝ) = (Fintype.card K:ℝ)-1 := by
    rw [show S = univ.erase 0 from rfl,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance),Nat.cast_one]
  rw [← hcard]
  have sub : S.image (fun a : K => a • c) ⊆ punctured K A := by
    intro u hu
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr ⟨smul_ne_zero (mem_erase.mp ha').1 nz,mem_univ _⟩
  calc
    _ = ∑ a ∈ S, flag (lin K A X (a • c) = 0) := by simp [map_smul,ker,flag]
    _ = ∑ y ∈ S.image (fun a : K => a • c), flag (lin K A X y = 0) :=
      by rw [sum_image (smul_left_injective K nz).injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => flag_pos _)

theorem pr_singular (ha : A.card = r) (hv : Fintype.card V = Fintype.card K ^ r) :
    pr (fun X : I → V => ¬ Bij K A X) ≤ 1 / ((Fintype.card K:ℝ)-1) := by
  have h : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  rw [le_div_iff₀ (by linarith),mul_comm]
  unfold pr
  rw [← av_mul]
  apply le_trans (av_mono (singular_cost ha hv))
  rw [av_sum (punctured K A) (fun c (X : I → V) => flag (lin K A X c = 0))]
  have hh : ((punctured K A).card:ℝ) ≤ Fintype.card V := by
    rw [← coeff_card ha hv]
    exact_mod_cast card_le_univ _
  calc
    _ = ∑ _ ∈ punctured K A, (1:ℝ)/Fintype.card V :=
      sum_congr rfl fun c hc => pr_kernel c (mem_erase.mp hc).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
      exact hh

end SuperSauer.AffineCap
