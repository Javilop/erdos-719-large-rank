import Assembly
import CapCost
import Decomposition

/- Finite face-cover reduction, Lemma 5. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable {R P Y Z R' P' : Family α}

variable [Fintype α] {G : Family α} {p : ℝ}

/-- The exact estimate valid for each actual family G with a local cap. -/
theorem finite_cover (g : Regime r t q L)
    (hu : Uniform r G) (hd : p * (Nat.choose (Fintype.card α) r:ℝ) ≤ G.card)
    (hc : Cap r t G) (hp0 : 0 ≤ p)
    (hf : Uniform (r+1) F) (maxi : MaximalSize F M) :
    ∃ C : Family α, Uniform r C ∧ Covers F C ∧ (C.card:ℝ) ≤ factor r t L p * M.card := by
  by_cases hm : 0 < M.card
  case neg =>
    have emp : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨U,hu,_⟩ := maxi.hit hx
      exact hm (card_pos.mpr ⟨U,hu⟩)
    subst F
    exact ⟨∅,by simp [Uniform],by simp [Covers],by simp [show M.card = 0 by omega]⟩
  let B := (overlap F M).filter (fun X => (contacts M X).card ≤ t)
  let H := (overlap F M).filter (fun X => t < (contacts M X).card)
  have incl (X) (hx : X ∈ B) := mem_overlap.mp (mem_filter.mp hx).1
  have incl' (X) (hx : X ∈ H) := mem_overlap.mp (mem_filter.mp hx).1
  have sub : B ⊆ F := fun _ h => (incl _ h).1
  have sub' : H ⊆ F := fun _ h => (incl' _ h).1
  have both : overlap F M ⊆ B ∪ H := by
    intro X hx
    rcases le_or_gt (contacts M X).card t with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have small : Light r t M B :=
    ⟨fun X hx => hf X (maxi.1 hx),maxi.2.1,fun X hx => hf X (sub hx),
     fun X hx => (incl X hx).2.1,
     fun X hx => long_contact maxi (sub hx) (incl X hx).2.1 (incl X hx).2.2,
     fun _ hx => (mem_filter.mp hx).2⟩
  obtain ⟨Y,R,P,pe,sm,rb,pb⟩ := reduce_all g maxi hm small sub
  have ly := small.sub pe.sub
  obtain ⟨Z,hZ,pay⟩ := deletion_choice g hu hd hc hp0 small.centres small.pack pe.reserve rb pb
    ly.size ly.outside sm.le (fun _ hx => hf _ (sub' hx)) (fun X hx => (incl' X hx).2.1)
    (fun _ hx => (mem_filter.mp hx).2)
  exact assemble maxi hf pe sub sub' both hZ pay

/-- Finite density input on a ground set of size n. -/
def DenseCap (r t n : ℕ) (p : ℝ) :=
  ∃ G : Family (Fin n), Uniform r G ∧ Cap r t G ∧ p * (n.choose r:ℝ) ≤ G.card

theorem cover_of_cap {n : ℕ} (g : Regime r t q L) (hp : 0 ≤ p)
    (cap : DenseCap r t n p) (F M : Family (Fin n)) (hf : Uniform (r+1) F)
    (hm : MaximalSize F M) :
    ∃ C : Family (Fin n), Uniform r C ∧ Covers F C ∧ (C.card:ℝ) ≤ factor r t L p * M.card := by
  obtain ⟨G,hu,hc,hd⟩ := cap
  exact finite_cover g hu (by simpa using hd) hc hp hf hm

theorem erdos_719_of_cap {n : ℕ} (g : Regime r t q L) (hp : 0 ≤ p)
    (cap : DenseCap r t n p) (law : factor r t L p ≤ r) (H : Family (Fin n))
    (h : H.IsUniform r) : ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  apply erdos_719_of_cover h
  intro F M hf hm
  obtain ⟨C,u,c,b⟩ := cover_of_cap g hp cap F M hf hm
  have le : (C.card:ℝ) ≤ (r:ℝ)*M.card := b.trans (mul_le_mul_of_nonneg_right law (by positivity))
  exact ⟨C,u,c,by exact_mod_cast le⟩

end SuperSauer
