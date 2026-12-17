import Coins
import Mathlib.Data.Finset.Max

/- Counting independent sets by their choices near a vertex. -/
set_option autoImplicit false
open Finset
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {V : Finset α} {N : α → Finset α} {t : ℕ}

structure TriangleFree (V : Finset α) (N : α → Finset α) : Prop where
  inside : ∀ v ∈ V, N v ⊆ V
  loop : ∀ v ∈ V, v ∉ N v
  sym : ∀ v ∈ V, ∀ u ∈ V, u ∈ N v → v ∈ N u
  flat : ∀ v ∈ V, ∀ u ∈ N v, Disjoint (N u) (N v)

def states (V : Finset α) (N : α → Finset α) : Finset (Finset α) :=
  V.powerset.filter fun I => ∀ u ∈ I, Disjoint I (N u)

theorem mem_states {I : Finset α} : I ∈ states V N ↔
    I ⊆ V ∧ ∀ u ∈ I, Disjoint I (N u) := by
  simp only [states, mem_filter, mem_powerset]

def atV (V : Finset α) (N : α → Finset α) (v : α) := (states V N).filter (v ∈ ·)
def freeAt (V : Finset α) (N : α → Finset α) (v : α) :=
  (states V N).filter fun I => Disjoint I (N v)
def available (N : α → Finset α) (v : α) (I : Finset α) :=
  (N v).filter fun u => Disjoint I (N u)

theorem freely (G : TriangleFree V N) {v : α} (hv : v ∈ V) :
    (freeAt V N v).card ≤ 2*(atV V N v).card := by
  let S := atV V N v
  have sub : freeAt V N v ⊆ S ∪ S.image (fun J => J.erase v) := by
    intro I hI
    obtain ⟨hs,hd⟩ := mem_filter.mp hI
    by_cases h : v ∈ I
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
    have h' : insert v I ∈ S := by
      refine mem_filter.mpr ⟨mem_states.mpr ⟨insert_subset hv (mem_states.mp hs).1,?_⟩,
        mem_insert_self _ _⟩
      intro u hu0
      refine disjoint_left.mpr fun w hw0 he => ?_
      rcases mem_insert.mp hu0 with rfl|hu
      · rcases mem_insert.mp hw0 with rfl|hw
        · exact G.loop _ hv he
        · exact disjoint_left.mp hd hw he
      rcases mem_insert.mp hw0 with rfl|hw
      · exact disjoint_left.mp hd hu (G.sym u ((mem_states.mp hs).1 hu) _ hv he)
      exact disjoint_left.mp ((mem_states.mp hs).2 _ hu) hw he
    exact mem_union_right _ (mem_image.mpr ⟨_,h',erase_insert h⟩)
  have he := (card_le_card sub).trans (card_union_le _ _)
  rw [two_mul]
  exact he.trans (Nat.add_le_add_left card_image_le _)

end SuperSauer.LogGain
