import Deletion

/- Average each of the three deterministic deletion costs. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {M B H : Finset α} {N E R : α → Finset α}
    {s : ℝ} {p : α → ℝ} {a b c : α} {D t : ℕ}

def sample (M B : Finset α) (s : ℝ) (p : α → ℝ)
    (f : Finset α → ℝ) : ℝ :=
  ∑ T ∈ (M ∪ B).powerset, mass (coins M s p) (M ∪ B) T * f T

def cond (N : α → Finset α) (s : ℝ) (p : α → ℝ) (a b : α) : ℝ :=
  s^(N b \ N a).card * p b

theorem mean_cost (s : ℝ) (p : α → ℝ) (out : ∀ a ∈ B, a ∉ M)
    (sub : ∀ a ∈ B, N a ⊆ M) (ha : a ∈ B) (hr : R a ⊆ B.erase a) :
    sample M B s p (fun T => countAt (selected B N T) R a) =
      val N s p a * ∑ b ∈ R a, cond N s p a b := by
  let H := selected B N
  let P (b : α) (T : Finset α) : ℝ := if a ∈ H T ∧ b ∈ H T then 1 else 0
  have rev (T : Finset α) :
      countAt (H T) R a = ∑ b ∈ R a, P b T := by
    by_cases h : a ∈ H T
    · simp only [countAt,P,h,true_and,if_true,sum_boole]
      rw [show (R a).filter (· ∈ H T) = H T ∩ R a by ext; simp [and_comm]]
    · simp [countAt,P,h]
  unfold sample
  change (∑ T ∈ (M ∪ B).powerset, mass (coins M s p) (M ∪ B) T * countAt (H T) R a) = _
  simp_rw [rev, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ne,mem⟩ := mem_erase.mp (hr hb)
  exact mean_pair s p out sub ha mem (Ne.symm ne)

theorem clean_cost (s : ℝ) (p : α → ℝ) (out : ∀ a ∈ B, a ∉ M)
    (sub : ∀ a ∈ B, N a ⊆ M) (ha : a ∈ B) (ok : Clean B N E) :
    sample M B s p (fun T => countAt (selected B N T) E a) =
      val N s p a * ∑ b ∈ E a, val N s p b := by
  rw [mean_cost s p out sub ha (ok.inside a ha)]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  unfold cond val
  rw [sdiff_eq_self_of_disjoint (ok.free a ha b hb).symm]

theorem triangle_cost (s : ℝ) (p : α → ℝ) (out : ∀ a ∈ B, a ∉ M)
    (sub : ∀ a ∈ B, N a ⊆ M) (ha : a ∈ B) (ok : Clean B N E) :
    sample M B s p (fun T => triangles (selected B N T) E a) =
      val N s p a * ∑ b ∈ E a, val N s p b * ∑ c ∈ E a ∩ E b, val N s p c := by
  unfold sample triangles
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨nab,bb⟩ := mem_erase.mp (ok.inside a ha hb)
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨ca,cb⟩ := mem_inter.mp hc
  obtain ⟨nac,cc⟩ := mem_erase.mp (ok.inside a ha ca)
  have nbc := (mem_erase.mp (ok.inside b bb cb)).1
  rw [← mul_assoc]
  exact mean_triple s p out sub ha bb cc nab.symm nac.symm nbc.symm
    (ok.free _ ha _ hb) (ok.free _ ha _ ca) (ok.free _ bb _ cb)

end SuperSauer.LogGain
