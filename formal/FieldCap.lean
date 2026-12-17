import Rich
import Mathlib.FieldTheory.Finite.GaloisField

/- Odd fields within a factor three of any desired size. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {r h U N l q : ℕ} {ε : ℝ}

theorem size_field (hU : 0 < U) (hu : 3*U ≤ r) :
    ∃ l : ℕ, l ≠ 0 ∧ 3^l*U ≤ r ∧ r < 3*(3^l)*U := by
  let m := r/U
  have hm : 3 ≤ m := (Nat.le_div_iff_mul_le hU).mpr hu
  refine ⟨Nat.log 3 m, (Nat.log_pos (by decide : 1 < 3) hm).ne',
    (Nat.le_div_iff_mul_le hU).mp (Nat.pow_log_le_self _ (by omega : m ≠ 0)), ?_⟩
  apply (Nat.div_lt_iff_lt_mul hU).mp
  rw [mul_comm,← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem cube_rich (hl : l ≠ 0) (hq : q = 3^l) (he : 0 ≤ ε)
    (rank : 1 / ((q:ℝ)-1) ≤ ε) (outside : (N:ℝ) / (q:ℝ)^3 ≤ ε)
    (ht : (r:ℝ) / q < h)
    (tail : (r:ℝ) / q ≤ ε * (h - (r:ℝ)/q)^2) :
    Rich (Fin N) r (2*h) ((1-3*ε) / q) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := GaloisField 3 l
  let : Fintype K := Fintype.ofFinite K
  have eq : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card,hq]
    exact GaloisField.card 3 l hl
  have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have odd : (1:K) ≠ -1 := by
    intro w
    have d := eq_neg_iff_add_eq_zero.mp w
    have e : (1:K) = 3 - (1+1) := by ring
    rw [h3,d,sub_zero] at e
    exact one_ne_zero e
  obtain ⟨d,hd⟩ := nonsquare odd
  rw [← eq] at rank outside ht tail ⊢
  exact affine_rich hd he rank (by simpa using outside) ht tail

end SuperSauer.AffineCap
