import LogCoins
import LogBudgets

/- Costs of contacts with common owners. For high multiplicity we may
even count ordered owner pairs and still remain below the budget. -/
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
theorem base_cost (hX : X ⊆ adj B T) (hz : ∀ b ∈ X, (common M T b).card = 1)
    (hit : ∀ b ∈ X, Pays (basePart r M T) b) :
    (∑ b ∈ X, changeRate M t x s L a T b) ≤ 1/32 := by
  have hx := h.xpos
  have ht0 := g.tpos
  have ha := boost_pos t
  have size := (basePart_size hB.centres hB.pack (hB.size _ ht) (hB.outside T ht)).le.trans
    (hB.high T ht)
  have hi := sum_faces g.qpos.le (d:=x/(32*boost t*t)) (e:=boost t/x) (by positivity)
    (by positivity) (changeRate M t x s L a T) (fun b _ => g.cond_nn h M T b)
    (show X ⊆ B from fun _ hb => (mem_adj.mp (hX hb)).1)
    hit (fun A hA => cheap.reserve A (mem_basePart.mp hA).2.2)
    (fun b hb => (g.cond_one h (hz b hb)).le) size
  linarith only [hi,g.one_base h]

include hB g h ht in
theorem ext_cost (hX : X ⊆ adj B T) (hz : ∀ b ∈ X, (common M T b).card = 1)
    (hit : ∀ b ∈ X, ¬ Pays (basePart r M T) b) :
    (∑ b ∈ X, changeRate M t x s L a T b) ≤ 1/64 := by
  have hx := h.xpos
  have sub (b) (hb : b ∈ X) := mem_adj.mp (hX hb)
  have size : X.card ≤ t*(r+1) := external_bound hB.centres
    (fun b hb => hB.size b (sub b hb).1) (hB.size T ht) (hB.high T ht)
    (fun b hb => ⟨(sub b hb).2.1,card_pos.mp (by rw [hz b hb]; decide),(sub b hb).2.2,
      fun A hA hAb => hit b hb ⟨A,hA,hAb⟩⟩)
  have hi := trivial_sum X (changeRate M t x s L a T) ((boost t/x)*q^2) (by positivity)
    (fun b hb => (g.cond_one h (hz b hb)).le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one g.qpos.le g.qle (hB.low b (sub b hb).1)) (by positivity))) size
  push_cast at hi
  linarith only [hi,g.one_ext h]

include hB g h ht in
theorem high_cost (hX : X ⊆ adj B T) (hz : ∀ b ∈ X, 2 ≤ (common M T b).card) :
    (∑ b ∈ X, changeRate M t x s L a T b) ≤ 1/64 := by
  have sub (b) (hb : b ∈ X) := (mem_adj.mp (hX hb)).1
  have size := many_common_bound hB.centres hB.pack (fun b hb => hB.size b (sub b hb))
    (hB.high T ht) hz
  have hl : 0 < L := by linarith [g.bigL]
  have hg : 0 < growth t := by unfold growth; positivity
  have hi := trivial_sum X (changeRate M t x s L a T) ((t:ℝ)/(L*growth t)) (by positivity)
    (fun b hb => g.cond_high h M T b (hB.high b (sub b hb))) size
  push_cast at hi
  linarith only [hi,g.tiny]


include hB g h ht cheap in
theorem shared_cost :
    (∑ b ∈ badEdges M B T, changeRate M t x s L a T b) ≤ 1/16 := by
  classical
  let f := changeRate M t x s L a T
  let c (b : Finset α) := (common M T b).card
  let Y := badEdges M B T
  let W := Y.filter (fun b => c b = 1)
  let H := Y.filter (fun b => ¬ c b = 1)
  let P := Pays (basePart r M T)
  let A := W.filter P
  let E := W.filter (fun b => ¬ P b)
  have z : (∑ b ∈ Y, f b) = (∑ b ∈ A, f b) + (∑ b ∈ E, f b) + ∑ b ∈ H, f b := by
    rw [split_sum Y (fun b => c b = 1),split_sum W P]
  have hw : W ⊆ adj B T := (filter_subset _ Y).trans (filter_subset _ _)
  have p := base_cost hB g h ht cheap ((filter_subset _ W).trans hw)
      (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2) (fun b hb => (mem_filter.mp hb).2)
      (X:=A)
  have e := ext_cost hB g h ht ((filter_subset _ W).trans hw)
      (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2) (fun b hb => (mem_filter.mp hb).2)
      (X:=E)
  have y := high_cost hB g h ht ((filter_subset _ Y).trans (filter_subset _ _))
      (fun b hb => by
        obtain ⟨hy,h1⟩ := mem_filter.mp hb
        have h0 := (mem_filter.mp hy).2
        change 2 ≤ c b
        change c b ≠ 0 at h0
        omega) (X:=H)
  change (∑ b ∈ Y, f b) ≤ 1/16
  rw [z]
  unfold f
  linarith only [p,e,y]

end SuperSauer.LogGain
