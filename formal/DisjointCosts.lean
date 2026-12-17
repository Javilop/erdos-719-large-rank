import LogCoins
import LogBudgets

/- Costs of pairs and triples with disjoint centre sets. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable (hB : Light r t M B) (g : Range r t q L) (h : Scale q L x a s t)
    (ht : T ∈ B) (cheap : Limits r t q L x a M B) {X : Family α}

include hB g h ht cheap in
theorem degree_cost :
    (∑ b ∈ edges M B T, pi M t x s L a b) ≤ (degreeBound t:ℝ)/4 := by
  have hx := h.xpos
  have ha := h.apos
  have hs := g.spos h
  have hl : 0 < L := by linarith [g.bigL]
  have sub (b) (hb : b ∈ edges M B T) := mem_adj.mp (mem_filter.mp hb).1
  have size := card_le_card (sdiff_subset (s:=T.powersetCard r) (t:=base r M))
  rw [face_count (hB.size T ht)] at size
  have hi := sum_faces g.qpos.le (d:=x*L*a/16) (e:=boost t*s/x) (by positivity)
    (by positivity) (pi M t x s L a) (fun b _ => g.positive h M b)
    (show edges M B T ⊆ B from fun b hb => (sub b hb).1)
    (fun b hb => share_external hB.centres (hB.size T ht) (hB.size b (sub b hb).1)
       (sub b hb).2.2 (mem_filter.mp hb).2)
    (fun A hA => cheap.buy A (mem_powersetCard.mp (mem_sdiff.mp hA).1).2 (mem_sdiff.mp hA).2)
    (fun b _ => (g.score h M b).le) size
  rw [Nat.cast_add,Nat.cast_one] at hi
  exact hi.trans_eq (g.degree_budget h)

include hB g h ht cheap in
theorem pair_cost (hu : U ∈ edges M B T) :
    (∑ b ∈ edges M B T ∩ edges M B U, pi M t x s L a b) ≤
      (degreeBound t:ℝ)/(4*((r:ℝ)+1)) + (boost t:ℝ)*t^3/((r:ℝ)+1)^2 := by
  have hx := h.xpos
  have ha := h.apos
  have hs := g.spos h
  have hl : 0 < L := by linarith [g.bigL]
  have hq := g.qpos
  obtain ⟨ta,hz⟩ := mem_filter.mp hu
  obtain ⟨ub,ne,tu⟩ := mem_adj.mp ta
  have st := hB.size T ht
  have su := hB.size U ub
  obtain ⟨A,hA,hU⟩ := share_external hB.centres st su tu hz
  obtain ⟨htf,hn⟩ := mem_sdiff.mp hA
  obtain ⟨hT,ha'⟩ := mem_powersetCard.mp htf
  have eq := distinct_faces st su ne.symm hT hU ha'
  let X := edges M B T ∩ edges M B U
  have sub (b) (hb : b ∈ X) := mem_adj.mp (mem_filter.mp (mem_inter.mp hb).1).1
  rw [split_sum X (fun b => A ⊆ b)]
  apply add_le_add
  · have one : ({A} : Family α).card ≤ 1 := by simp
    have le := sum_faces g.qpos.le (d:=x*L*a/16) (e:=boost t*s/x) (by positivity)
      (by positivity) (pi M t x s L a) (fun b _ => g.positive h M b)
      (show X.filter (fun b => A ⊆ b) ⊆ B from fun b hb => (sub b (mem_filter.mp hb).1).1)
      (fun b hb => ⟨A,mem_singleton_self _,(mem_filter.mp hb).2⟩)
      (fun C hC => by rw [mem_singleton.mp hC]; exact cheap.buy _ ha' hn)
      (fun b _ => (g.score h M b).le) one
    simpa only [Nat.cast_one,one_mul,g.external_budget h] using le
  let Y := X.filter (fun b => ¬ A ⊆ b)
  have size : Y.card ≤ r+1 := by
    refine triangle_count st su ne.symm tu
      (fun b hb => hB.size b (sub b (mem_filter.mp hb).1).1) ?_
    intro b hb
    obtain ⟨hi,hb'⟩ := mem_filter.mp hb
    exact ⟨(sub b hi).2.2,(mem_adj.mp (mem_filter.mp (mem_inter.mp hi).2).1).2.2,
      by rw [← eq]; exact hb'⟩
  have ub' := trivial_sum Y (pi M t x s L a) ((boost t*s/x)*q^2) (by positivity)
    (fun b hb => (g.score h M b).le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one g.qpos.le g.qle (hB.low b (sub b (mem_filter.mp hb).1).1))
      (by positivity))) size
  rw [Nat.cast_add,Nat.cast_one] at ub'
  exact ub'.trans (g.union_budget h)

include hB g h ht cheap in
theorem all_triangles :
    (∑ b ∈ edges M B T, pi M t x s L a b *
      ∑ c ∈ edges M B T ∩ edges M B b, pi M t x s L a c) ≤ 1/16 := by
  refine le_trans ?_ g.tri_loss
  apply le_trans _ (mul_le_mul_of_nonneg_right (degree_cost hB g h ht cheap) (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
    (pair_cost hB g h ht cheap hb) (g.positive h M b)

end SuperSauer.LogGain
