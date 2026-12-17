import Few

/- Double-count the number of available choices at each vertex. -/
set_option autoImplicit false
open Finset
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {V : Finset α} {N : α → Finset α} {t : ℕ}

theorem count_avail (G : TriangleFree V N) {v : α} (hv : v ∈ V) :
    (∑ I ∈ states V N, (available N v I).card) ≤
      2 * ∑ u ∈ N v, (atV V N u).card := by
  calc
    _ = ∑ I ∈ states V N, ∑ u ∈ N v, (if Disjoint I (N u) then 1 else 0 : ℕ) := by
      exact sum_congr rfl fun I _ => by rw [sum_boole]; rfl
    _ = ∑ u ∈ N v, (freeAt V N u).card := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => by rw [sum_boole]; rfl
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun u hu => freely G (G.inside _ hv hu)

theorem at_vertex (G : TriangleFree V N) {v : α} (hv : v ∈ V) (ht : 0 < t)
    {D : ℕ} (hD : t * 2^(2*t) ≤ D) :
    t*(states V N).card ≤ D*(atV V N v).card + ∑ u ∈ N v, (atV V N u).card := by
  let S := states V N
  let g (I : Finset α) := (available N v I).card
  have b : 2*t*S.card ≤ 2*t*(S.filter fun I => g I < 2*t).card + ∑ I ∈ S, g I := by
    calc
      _ = ∑ _ ∈ S, 2*t := by simp [mul_comm]
      _ ≤ ∑ I ∈ S, (2*t*(if g I < 2*t then 1 else 0 : ℕ) + g I) := by
        refine sum_le_sum fun I _ => ?_
        split <;> simp
        omega
      _ = _ := by rw [sum_add_distrib,← mul_sum,sum_boole];rfl
  have c := Nat.mul_le_mul_left (2*t) (few_states G hv ht)
  have f := (b.trans (Nat.add_le_add c (count_avail G hv)))
  have e : 2*t*(2^(2*t)*(atV V N v).card) = 2*((t*2^(2*t))*(atV V N v).card) := by ring
  rw [e] at f
  change t*S.card ≤ _
  have g' := Nat.mul_le_mul_right (atV V N v).card hD
  rw [mul_assoc 2 t] at f
  omega

end SuperSauer.LogGain
