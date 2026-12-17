import Prune

/- A deterministic union bound. Costs count ordered neighbours and
ordered pairs completing a triangle, with all counts before pruning. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {M B H : Finset α} {N E R : α → Finset α}
    {s : ℝ} {p : α → ℝ} {a b c : α} {D t : ℕ}

def mark (H : Finset α) (a : α) : ℝ := if a ∈ H then 1 else 0
def countAt (H : Finset α) (R : α → Finset α) (a : α) : ℝ :=
  if a ∈ H then ((H ∩ R a).card : ℝ) else 0
def triangles (H : Finset α) (E : α → Finset α) (a : α) : ℝ :=
  ∑ b ∈ E a, ∑ c ∈ E a ∩ E b, (if a ∈ H ∧ b ∈ H ∧ c ∈ H then (1:ℝ) else 0)

theorem triangles_nonneg (H : Finset α) (E : α → Finset α) (a : α) :
    0 ≤ triangles H E a := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem has_triangle (ha : a ∈ H) (hb : b ∈ H ∩ E a) (hc : c ∈ H)
    (he : c ∈ E a ∩ E b) : 1 ≤ triangles H E a := by
  have n (b c : α) :
      0 ≤ (if a ∈ H ∧ b ∈ H ∧ c ∈ H then (1:ℝ) else 0) := by split <;> norm_num
  have p := single_le_sum (f:=fun u => if a ∈ H ∧ b ∈ H ∧ u ∈ H then (1:ℝ) else 0)
    (fun u _ => n b u) he
  rw [if_pos ⟨ha,(mem_inter.mp hb).1,hc⟩] at p
  refine p.trans ?_
  exact single_le_sum (f:=fun v => ∑ u ∈ E a ∩ E v,
    if a ∈ H ∧ v ∈ H ∧ u ∈ H then (1:ℝ) else 0)
    (fun v _ => sum_nonneg fun u _ => n v u) (mem_inter.mp hb).2

theorem deletion (H : Finset α) (R E : α → Finset α) (a : α) (D : ℕ) (hd : 0 < D) :
    mark H a ≤ mark (prune H R E D) a + countAt H R a +
      countAt H E a / D + triangles H E a := by
  have tr := triangles_nonneg H E a
  have nd : 0 ≤ countAt H E a / D := div_nonneg
    (by unfold countAt;split <;> positivity) (by positivity)
  have nr : 0 ≤ countAt H R a := by unfold countAt;split <;> positivity
  have nt : 0 ≤ mark (prune H R E D) a := by unfold mark;split <;> norm_num
  by_cases ha : a ∈ H
  · rw [show mark H a = 1 by simp [mark,ha]]
    by_cases hr : Disjoint H (R a)
    · by_cases he : (H ∩ E a).card ≤ D
      · by_cases hh : ∀ b ∈ H ∩ E a, Disjoint H (E a ∩ E b)
        · have e : mark (prune H R E D) a = 1 :=
            if_pos (mem_filter.mpr ⟨ha,hr,he,hh⟩)
          linarith
        push Not at hh
        obtain ⟨b,hb,hb'⟩ := hh
        obtain ⟨c,hc,hc'⟩ := not_disjoint_iff.mp hb'
        linarith [has_triangle ha hb hc hc']
      have le : 1 ≤ countAt H E a / D := by
        unfold countAt
        rw [if_pos ha]
        rw [le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast (lt_of_not_ge he).le
      linarith
    have le : 1 ≤ countAt H R a := by
      obtain ⟨c,hc,hc'⟩ := not_disjoint_iff.mp hr
      have pos : 1 ≤ (H ∩ R a).card := card_pos.mpr ⟨c,mem_inter.mpr ⟨hc,hc'⟩⟩
      unfold countAt
      rw [if_pos ha]
      exact_mod_cast pos
    linarith
  rw [show mark H a = 0 by simp [mark,ha]]
  linarith

end SuperSauer.LogGain
