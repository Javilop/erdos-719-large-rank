import LogLoss
import LogReduce
import FixedCap

/- The explicit part of Theorem 1 and both assertions of Corollary 2. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {d n r t : ℕ} {q L p : ℝ}

/-- Explicit integral bound, with the subtracted term on the left. -/
theorem logarithmic_explicit :
    ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 2^(1024*d) ≤ r+1 →
    ∀ (n : ℕ) (F M : Family (Fin n)), Uniform (r+1) F → MaximalSize F M →
      ∃ C : Family (Fin n), Uniform r C ∧ Covers F C ∧
        C.card + 3*d*M.card ≤ (r+3)*M.card := by
  intro d hd r hr n F M hf hm
  let t := 64*d
  have g : Range r t ((t:ℝ)/(r+1)) 4096 :=
    ⟨by unfold t;omega,by rw [show 16*t = 1024*d by unfold t; ring];exact hr,rfl,rfl⟩
  have cap := fixed_density g.cutoff (rfl : t = 64*d) g.fifth n
  have hp : 0 ≤ explicitRate d r := by unfold explicitRate;positivity
  obtain ⟨C,u,c,b⟩ := cover_of_cap g hp cap F M hf hm
  have bound := b.trans (mul_le_mul_of_nonneg_right (fixed_loss g rfl) (by positivity))
  refine ⟨C,u,c,?_⟩
  have h : (C.card:ℝ) + 3*d*M.card ≤ ((r:ℝ)+3)*M.card := by linarith only [bound]
  exact_mod_cast h

/-- Decomposition with the saving measured in maximum packing units. -/
theorem decomposition_margin :
    ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 2^(1024*d) ≤ r+1 →
    ∀ (n : ℕ) (H M : Family (Fin n)), H.IsUniform r → MaximalSize (simplices H r) M →
      ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card + 3*(d-1)*M.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) := by
  intro d hd r hr n H M hu hm
  obtain ⟨C,u,c,b⟩ := logarithmic_explicit d hd r hr n _ M
    (fun U h => (simplex.mp h).1) hm
  have bound := after_cover hu u c
  obtain ⟨D,s,l⟩ := partition_of_packing hu hm.1 hm.2.1
  refine ⟨D,s,?_⟩
  have e : 3*d*M.card = 3*(d-1)*M.card + 3*M.card := by
    conv => lhs;rw [← Nat.sub_add_cancel hd]
    ring
  rw [e,add_mul] at b
  omega

/-- The Erdős–Sauer conclusion under the explicit threshold alone. -/
theorem erdos_719_explicit :
    ∀ r : ℕ, 2^1024 ≤ r+1 → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n H h
  obtain ⟨M,hm⟩ := pack_exists (simplices H r)
  have h1 : 2^(1024*1) ≤ r+1 := by rw [Nat.mul_one]; exact hr
  obtain ⟨D,hD,le⟩ := decomposition_margin 1 le_rfl r h1 n H M h hm
  exact ⟨D,hD,by simpa using le⟩

end SuperSauer.LogGain
