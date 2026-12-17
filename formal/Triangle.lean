import GraphSum

/- A uniform independent set in a triangle-free graph yields a large
deterministic independent set. All counts here are integers. -/
set_option autoImplicit false
open Finset
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {V : Finset α} {N : α → Finset α} {t : ℕ}

theorem large_indep (G : TriangleFree V N) (ht : 0 < t)
    {A D : ℕ} (hD : t * 2^(2*t) ≤ D) (scale : 4*D = A*t)
    (deg : ∀ v ∈ V, (N v).card ≤ D) :
    ∃ I ∈ states V N, 2*V.card ≤ A*I.card := by
  let S := states V N
  have hn : S.Nonempty := ⟨∅,mem_states.mpr ⟨empty_subset _,by simp⟩⟩
  obtain ⟨I,hi,hm⟩ := exists_max_image S Finset.card hn
  refine ⟨I,hi,?_⟩
  have e : (∑ J ∈ S, J.card) ≤ S.card*I.card := by
    simpa using sum_le_sum (s:=S) (f:=Finset.card) (g:=fun _ => I.card) hm
  have h := (total_states G ht hD deg).trans (Nat.mul_le_mul_left _ e)
  have he : (t*S.card)*(2*V.card) ≤ (t*S.card)*(A*I.card) := by
    calc
      _ = 2*(V.card * (t*S.card)) := by ring
      _ ≤ 2*(2*D*(S.card*I.card)) := Nat.mul_le_mul_left _ h
      _ = (4*D)*S.card*I.card := by ring
      _ = _ := by rw [scale]; ring
  exact Nat.le_of_mul_le_mul_left he (Nat.mul_pos ht (card_pos.mpr hn))

def boost (t : ℕ) := 2^(3*t)
def degreeBound (t : ℕ) := 2^(3*t-2) * t

theorem degree_spec (ht : 2 ≤ t) :
    t*2^(2*t) ≤ degreeBound t ∧ 4*degreeBound t = boost t * t := by
  unfold degreeBound boost
  constructor
  · rw [mul_comm t]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [← mul_assoc,show 4 = (2:ℕ)^2 by decide, ← pow_add,show 2+(3*t-2) = 3*t by omega]

theorem triangle_extraction (G : TriangleFree V N) (ht : 2 ≤ t)
    (deg : ∀ v ∈ V, (N v).card ≤ degreeBound t) :
    ∃ I ∈ states V N, 2*V.card ≤ boost t*I.card :=
  large_indep G (by omega) (degree_spec ht).1 (degree_spec ht).2 deg

end SuperSauer.LogGain
