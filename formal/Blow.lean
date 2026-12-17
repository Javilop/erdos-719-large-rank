import Averages
import Mathlib.Algebra.Group.Fin.Basic

/- A blow-up of a local cap, using one auxiliary colour for each vertex. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {I J : Type*} [DecidableEq I] [DecidableEq J] {T : Finset I}
    {B : Family I} {G : Family J} {r t n N : ℕ}

theorem lift_cap (cap : Cap r t G) (ht : 2 ≤ t) (f : I → J)
    (inj : ∀ X ∈ B, Set.InjOn f (↑X : Set I))
    (inside : ∀ X ∈ B, X.image f ∈ G) : Cap r t B := by
  intro T hT
  let L := T.powersetCard r ∩ B
  by_cases good : Set.InjOn f (↑T : Set I)
  · have size : (T.image f).card = r+1 := (card_image_iff.mpr good).trans hT
    have inc : L.image (fun X => X.image f) ⊆ (T.image f).powersetCard r ∩ G := by
      intro A ha
      obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨he,hb⟩ := mem_inter.mp hx
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
      exact mem_inter.mpr ⟨mem_powersetCard.mpr
        ⟨image_mono f hs,(card_image_iff.mpr (inj X hb)).trans hc⟩,inside X hb⟩
    have eq : Set.InjOn (fun X => X.image f) (↑L : Set (Finset I)) := by
      intro X hx Y hy hxy
      have sub (A) (ha : A ∈ L) : A ⊆ T := (mem_powersetCard.mp (mem_inter.mp ha).1).1
      have e : f '' (X:Set I) = f '' (Y:Set I) := by
        simpa using congrArg (fun (Z : Finset J) => (Z : Set J)) hxy
      exact coe_injective ((good.image_eq_image_iff
         (show (↑X : Set I) ⊆ ↑T from sub _ hx)
         (show (↑Y : Set I) ⊆ ↑T from sub _ hy)).mp e)
    have h := (card_le_card inc).trans (cap _ size)
    rw [card_image_iff.mpr eq] at h
    exact h
  · unfold Set.InjOn at good
    push Not at good
    obtain ⟨i,hi,j,hj,he,hne⟩ := good
    have inc : L ⊆ {T.erase i,T.erase j} := by
      intro A ha
      obtain ⟨hs,hb⟩ := mem_inter.mp ha
      obtain ⟨k,_,rfl⟩ := single_omission hT hs
      by_cases ki : i=k
      · simp [ki]
      by_cases kj : j=k
      · simp [kj]
      exact (hne (inj _ hb (mem_erase.mpr ⟨ki,hi⟩) (mem_erase.mpr ⟨kj,hj⟩) he)).elim
    exact (card_le_card inc).trans ((card_le_two).trans ht)

open scoped Classical
theorem collision [NeZero N] (i j : Fin n) (hne : j ≠ i) :
    pr (fun f : Fin n → Fin N => f i = f j) = 1 / (N:ℝ) := by
  let d (f : Fin n → Fin N) := f i - f j
  have he (f : Fin n → Fin N) : (f i = f j) = (d f = 0) := by simp [d,sub_eq_zero]
  simp_rw [he]
  have e : (1:ℝ)/N = (1:ℝ)/Fintype.card (Fin N) := by rw [Fintype.card_fin]
  rw [e]
  apply pr_uniform d 0
  intro w
  refine ⟨Equiv.addRight (Pi.single i w),fun f => ?_⟩
  change d (f + Pi.single i w) = w ↔ d f = 0
  simp only [d,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne,add_zero]
  rw [show f i + w - f j = (f i - f j) + w by abel]
  simp

theorem label_bad [NeZero N] {T : Finset (Fin n)} (hr : T.card = r) :
    pr (fun f : Fin n → Fin N => ¬Set.InjOn f (↑T : Set (Fin n))) ≤ (r:ℝ)^2/N := by
  let P (i : Fin n) (f : Fin n → Fin N) := ∃ j ∈ T.erase i, f i = f j
  have bad (f : Fin n → Fin N) (hn : ¬Set.InjOn f (↑T : Set (Fin n))) :
      ∃ i ∈ T, P i f := by
    unfold Set.InjOn at hn
    push Not at hn
    obtain ⟨i,hi,j,hj,eq,ne⟩ := hn
    exact ⟨i,hi,j,mem_erase.mpr ⟨ne.symm,hj⟩,eq⟩
  refine (pr_mono bad).trans ((pr_union T P).trans ?_)
  have step (i : Fin n) : pr (P i) ≤ (r:ℝ)/N := by
    apply (pr_union (T.erase i) (fun j (f : Fin n → Fin N) => f i = f j)).trans
    calc
      _ = ∑ _ ∈ T.erase i,(1:ℝ)/N :=
        sum_congr rfl fun j hj => collision i j (mem_erase.mp hj).1
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast ((card_le_card (erase_subset i T)).trans hr.le)) (by positivity)
  exact (sum_le_sum (s:=T) (fun i _ => step i)).trans_eq (by
    rw [sum_const,nsmul_eq_mul,hr,← mul_div_assoc,sq])

end SuperSauer.AffineCap
