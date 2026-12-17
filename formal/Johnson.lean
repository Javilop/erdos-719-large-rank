import Heavy
import Prune

/- Split touching neighbours by shared centre coins. The last lemma
counts triangles which are not incident with the same face. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

def edges (M B : Family α) (T : Finset α) :=
  (adj B T).filter fun X => (common M T X).card = 0

def badEdges (M B : Family α) (T : Finset α) :=
  (adj B T).filter fun X => (common M T X).card ≠ 0

theorem clean (M B : Family α) : Clean B (contacts M) (edges M B) := by
  classical
  refine ⟨fun _ _ => (filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · intro T ht X hx
    obtain ⟨had,h0⟩ := mem_filter.mp hx
    obtain ⟨_,ne,tt⟩ := mem_adj.mp had
    refine mem_filter.mpr ⟨mem_adj.mpr ⟨ht,ne.symm,tt.symm⟩,?_⟩
    change (contacts M X ∩ contacts M T).card = 0
    rw [inter_comm]
    exact h0
  intro T _ X hx
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp hx).2)

theorem triangle_count {X : Family α} (hu : U.card = r+1) (hv : V.card = r+1)
    (hne : U ≠ V) (ht : Touch U V) (hf : Uniform (r+1) X)
    (both : ∀ Z ∈ X, Touch U Z ∧ Touch V Z ∧ ¬ U ∩ V ⊆ Z) :
    X.card ≤ r+1 := by
  have ha := own_face hu hv hne ht
  have su := card_union_add_card_inter U V
  have sub : X ⊆ (U ∩ V).image (fun x => (U ∪ V).erase x) := by
    intro Z hz
    obtain ⟨tu,tv,h⟩ := both Z hz
    obtain ⟨x,hx,hxz⟩ := not_subset.mp h
    obtain ⟨xu,xv⟩ := mem_inter.mp hx
    refine mem_image.mpr ⟨x,hx,eq_of_subset_of_card_le ?_ ?_⟩
    · intro y hy
      obtain ⟨ne,mem⟩ := mem_erase.mp hy
      exact (mem_union.mp mem).elim (fun h => tu.keep xu hxz h ne) (fun h => tv.keep xv hxz h ne)
    rw [card_erase_of_mem (mem_union_left V xu),hf Z hz]
    omega
  exact (card_le_card sub).trans (card_image_le.trans (by omega))

end SuperSauer.LogGain
