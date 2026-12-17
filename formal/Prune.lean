import Triangle
import ThreeCoins

/- R and E are the shared and disjoint adjacencies, respectively.
All three deletion tests refer to the sample before any deletion. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {M B H : Finset α} {N E R : α → Finset α}
    {s : ℝ} {p : α → ℝ} {a b c : α} {D t : ℕ}

def prune (H : Finset α) (R E : α → Finset α) (D : ℕ) :=
  H.filter fun a => Disjoint H (R a) ∧ (H ∩ E a).card ≤ D ∧
    ∀ b ∈ H ∩ E a, Disjoint H (E a ∩ E b)

structure Clean (B : Finset α) (N E : α → Finset α) : Prop where
  inside : ∀ a ∈ B, E a ⊆ B.erase a
  sym : ∀ a ∈ B, ∀ b ∈ E a, a ∈ E b
  free : ∀ a ∈ B, ∀ b ∈ E a, Disjoint (N a) (N b)

theorem sparse (R : α → Finset α) (h : H ⊆ B) (ok : Clean B N E) (ht : 2 ≤ t) :
    ∃ I ⊆ H, 2*(prune H R E (degreeBound t)).card ≤ boost t*I.card ∧
      ∀ a ∈ I, ∀ b ∈ I, b ∉ R a ∧ b ∉ E a := by
  let V := prune H R E (degreeBound t)
  let A (a : α) := V ∩ E a
  have sub : V ⊆ H := filter_subset _ _
  have g : TriangleFree V A := by
    refine ⟨fun _ _ => inter_subset_left,?_,?_,?_⟩
    · exact fun a ha he =>
        (mem_erase.mp (ok.inside a (h (sub ha)) (mem_inter.mp he).2)).1 rfl
    · exact fun a ha b _ he =>
        mem_inter.mpr ⟨ha,ok.sym a (h (sub ha)) b (mem_inter.mp he).2⟩
    intro a ha b hb
    obtain ⟨bv,be⟩ := mem_inter.mp hb
    refine disjoint_left.mpr fun c hc he => ?_
    have tri := (mem_filter.mp ha).2.2.2 b (mem_inter.mpr ⟨sub bv,be⟩)
    exact disjoint_left.mp tri (sub (mem_inter.mp hc).1)
      (mem_inter.mpr ⟨(mem_inter.mp he).2,(mem_inter.mp hc).2⟩)
  have deg : ∀ a ∈ V, (A a).card ≤ degreeBound t := by
    intro a ha
    exact (card_le_card (inter_subset_inter sub (Subset.refl (E a)))).trans
      (mem_filter.mp ha).2.2.1
  obtain ⟨I,hi,le⟩ := triangle_extraction g ht deg
  obtain ⟨iv,ind⟩ := mem_states.mp hi
  refine ⟨I,iv.trans sub,le,fun a ha b hb => ⟨?_,?_⟩⟩
  · exact disjoint_left.mp (mem_filter.mp (iv ha)).2.1 (sub (iv hb))
  exact fun he => disjoint_left.mp (ind a ha) hb (mem_inter.mpr ⟨iv hb,he⟩)

end SuperSauer.LogGain
