import Spread
import Extra
import ColumnRank
import Gate

/- Retain a large share of the projected sets with short zero lists. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {K I V : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  {A T U : Finset I} {i j : I} {r h : ℕ} {a : V} {d z : K} {X : I → V} {Y : I → W K}
open scoped Classical
variable [Fintype K] [Fintype V] {ε : ℝ}

def Short (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (X : I → V) (A : Finset I) (h : ℕ) (a : V) :=
  ∃ c : ↥A → K, lin K A X c = a ∧ ZeroFew h c

theorem short_bound (A : Finset I) (ht : meanZero K (↥A) < h)
    (tail : meanZero K (↥A) ≤ ε * (h - meanZero K (↥A))^2) :
    pr (fun c : ↥A → K => ¬ZeroFew h c) ≤ ε := by
  let m := meanZero K (↥A)
  have hp : 0 < (h - m)^2 := pow_pos (sub_pos.mpr ht) _
  apply le_of_mul_le_mul_left _ hp
  unfold pr
  rw [← av_mul]
  have dom (c : ↥A → K) : (h - m)^2 * flag (¬ZeroFew h c) ≤ (zeros c - m)^2 := by
    by_cases hz : ZeroFew h c
    · simp [hz,flag,sq_nonneg]
    rw [flag,if_pos hz,mul_one]
    have eq : zeros c = ((univ.filter (fun i => c i = 0)).card:ℝ) := by
      simp only [zeros,flag,sum_boole]
    have low : (h:ℝ) ≤ zeros c := by
      rw [eq]
      exact_mod_cast Nat.le_of_not_gt hz
    exact pow_le_pow_left₀ (sub_nonneg.mpr ht.le) (by linarith only [low]) 2
  rw [mul_comm _ ε]
  exact (av_mono dom).trans (zero_dispersion.trans tail)

theorem short_many (hX : Bij K A X) (ha : A.card = r)
    (ht : (r:ℝ) / Fintype.card K < h)
    (tail : (r:ℝ) / Fintype.card K ≤ ε * (h - (r:ℝ)/Fintype.card K)^2) :
    1-ε ≤ pr (Short K X A h) := by
  let e := Equiv.ofBijective _ hX
  have equ : meanZero K (↥A) = (r:ℝ)/Fintype.card K := by
    rw [meanZero,Fintype.card_coe,ha]
  rw [← equ] at ht tail
  have low := short_bound A ht tail
  rw [pr_not (fun c : ↥A → K => ZeroFew h c)] at low
  unfold pr at *
  rw [← av_equiv e]
  apply le_trans (b:=av (fun c : ↥A → K => flag (ZeroFew h c))) (by linarith only [low])
  exact av_mono fun c => flag_le (fun hc => ⟨c,rfl,hc⟩)

omit [DecidableEq I] [Fintype V] in
theorem level_many (d : K) (hX : Bij K A X) (cl : Clear A X Y)
    (sh : Short K X A h a) :
    1 / (Fintype.card K:ℝ) ≤ pr (fun z => Good X Y a h d z A) := by
  obtain ⟨c,hc,small⟩ := sh
  have he : pr (fun z => z = height d (lin K A Y c)) = 1 / (Fintype.card K:ℝ) := by
    simp [pr,av,flag]
  rw [← he]
  exact pr_mono fun z hz => ⟨hX,cl,c,hc,small,hz.symm⟩

end SuperSauer.AffineCap
