import Faces
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/- Geometry of uniform relabellings on a single simplex. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {R P Y Z R' P' : Family α}

variable {G J : Family α}

def Cap (r t : ℕ) (G : Family α) :=
  ∀ X : Finset α, X.card = r+1 → (X.powersetCard r ∩ G).card ≤ t

omit [DecidableEq α] in
theorem move_face (h : A.card = C.card) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = C := by
  classical
  let e : ↥A ≃ ↥C := (A.equivFinOfCardEq h).trans C.equivFin.symm
  let σ : Equiv.Perm α := Equiv.extendSubtype (p:=fun x => x ∈ A) (q:=fun x => x ∈ C) e
  refine ⟨σ,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  exact Equiv.extendSubtype_mem (p:=fun z => z ∈ A) (q:=fun z => z ∈ C) e _ hy

theorem single_omission (ht : T.card = r+1) (ha : A ∈ T.powersetCard r) :
    ∃ i ∈ T, A = T.erase i := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  obtain ⟨i,hi,he⟩ := exists_eq_insert_iff.mpr ⟨hs, by omega⟩
  exact ⟨i,he ▸ mem_insert_self _ _,by rw [← he,erase_insert hi]⟩

theorem preserve_swap {i j : α} (hi : i ∈ T) (hj : j ∈ T) :
    T.map (Equiv.swap i j).toEmbedding = T := by
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  change Equiv.swap i j a ∈ T
  by_cases h : a = i
  · simpa only [h,Equiv.swap_apply_left] using hj
  by_cases h' : a = j
  · simpa only [h',Equiv.swap_apply_right] using hi
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  exact ha

theorem move_inside (ht : T.card = r+1) (hj : J ⊆ T.powersetCard r)
    (ha : A ∈ T.powersetCard r \ J) (hc : C ∈ T.powersetCard r \ J) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = C ∧ ∀ D ∈ J, D.map σ.toEmbedding = D := by
  obtain ⟨i,hi,ea⟩ := single_omission ht (mem_sdiff.mp ha).1
  obtain ⟨j,hj',ec⟩ := single_omission ht (mem_sdiff.mp hc).1
  refine ⟨Equiv.swap i j,?_,?_⟩
  · rw [ea,ec,map_erase,preserve_swap hi hj']
    simp
  intro D hD
  obtain ⟨v,hv,ed⟩ := single_omission ht (hj hD)
  have ni : v ≠ i := by
    rintro rfl
    exact (mem_sdiff.mp ha).2 ((ed.trans ea.symm) ▸ hD)
  have nj : v ≠ j := by
    rintro rfl
    exact (mem_sdiff.mp hc).2 ((ed.trans ec.symm) ▸ hD)
  rw [ed,map_erase,preserve_swap hi hj']
  simp [Equiv.swap_apply_of_ne_of_ne ni nj]

def labels (G : Family α) (σ : Equiv.Perm α) (K : Family α) :=
  K.filter (fun A => A.map σ.toEmbedding ∈ G)

theorem labels_size (G : Family α) (σ : Equiv.Perm α) (X : Finset α) (r : ℕ) :
    (labels G σ (X.powersetCard r)).card =
    ((X.map σ.toEmbedding).powersetCard r ∩ G).card := by
  rw [← card_map (mapEmbedding σ.toEmbedding).toEmbedding (s:=labels _ _ _),
    powersetCard_map]
  congr 1
  ext A
  simp only [labels,mem_map,mem_filter,mem_inter]
  constructor
  · rintro ⟨T,⟨hc,hm⟩,rfl⟩
    exact ⟨⟨T,hc,rfl⟩,hm⟩
  · rintro ⟨⟨T,hc,rfl⟩,hm⟩
    exact ⟨T,⟨hc,hm⟩,rfl⟩

end SuperSauer
