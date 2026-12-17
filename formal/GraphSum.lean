import Occupancy

/- Sum the local inequalities and use symmetry of the neighbourhoods. -/
set_option autoImplicit false
open Finset
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {V : Finset α} {N : α → Finset α} {t : ℕ}

theorem count_states (V : Finset α) (N : α → Finset α) :
    (∑ u ∈ V, (atV V N u).card) = ∑ I ∈ states V N, I.card := by
  calc
    _ = ∑ u ∈ V, ∑ I ∈ states V N, (if u ∈ I then 1 else 0 : ℕ) := by
      exact sum_congr rfl fun u _ => by rw [sum_boole]; rfl
    _ = ∑ I ∈ states V N, I.card := by
      rw [sum_comm]
      refine sum_congr rfl fun I hI => ?_
      rw [sum_boole]
      have he : V.filter (· ∈ I) = I := by
        ext u
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_states.mp hI).1 h,h⟩⟩
      rw [he]; rfl

theorem swap_nb (G : TriangleFree V N) (f : α → ℕ) :
    (∑ v ∈ V, ∑ u ∈ N v, f u) = ∑ u ∈ V, (N u).card * f u := by
  calc
    _ = ∑ v ∈ V, ∑ u ∈ V, if v ∈ N u then f u else 0 := by
      refine sum_congr rfl fun v hv => ?_
      rw [← sum_filter]
      have e : V.filter (v ∈ N ·) = N v := by
        ext u
        exact mem_filter.trans ⟨fun h => G.sym u h.1 v hv h.2,
          fun h => ⟨G.inside _ hv h,G.sym v hv u (G.inside _ hv h) h⟩⟩
      rw [e]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_filter]
      have e : V.filter (· ∈ N u) = N u := by
        ext v
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨G.inside _ hu h,h⟩⟩
      rw [e];simp

theorem total_states (G : TriangleFree V N) (ht : 0 < t)
    {D : ℕ} (hD : t * 2^(2*t) ≤ D) (deg : ∀ v ∈ V, (N v).card ≤ D) :
    V.card * (t*(states V N).card) ≤
      2*D*(∑ I ∈ states V N, I.card) := by
  let f (u : α) := (atV V N u).card
  calc
    _ = ∑ _ ∈ V, t*(states V N).card := by simp
    _ ≤ ∑ v ∈ V, (D*f v + ∑ u ∈ N v, f u) :=
      sum_le_sum fun _ hv => at_vertex G hv ht hD
    _ = (∑ v ∈ V, D*f v) + ∑ v ∈ V, (N v).card * f v := by
      rw [sum_add_distrib,swap_nb G]
    _ ≤ (∑ v ∈ V, D*f v) + ∑ v ∈ V, D*f v :=
      Nat.add_le_add_left (sum_le_sum fun v hv => Nat.mul_le_mul_right _ (deg v hv)) _
    _ = _ := by
      rw [← mul_sum, ← count_states]
      unfold f
      ring

end SuperSauer.LogGain
