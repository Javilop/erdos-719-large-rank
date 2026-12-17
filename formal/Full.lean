import AffineDensity

set_option autoImplicit false
open Finset Real Sauer
noncomputable section
namespace SuperSauer

/-- Theorem 1. The face-cover estimate for arbitrary finite families. -/
theorem face_cover_large_rank :
    ∀ c : ℝ, 0 < c → c < 1/4 → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ (n : ℕ) (F M : Family (Fin n)), Uniform (r+1) F → MaximalSize F M →
      ∃ C : Family (Fin n), Uniform r C ∧ Covers F C ∧
        (C.card:ℝ) ≤ ((r:ℝ)+1-c*(log ((r:ℝ)+1) / log (log ((r:ℝ)+1)))) * M.card := by
  exact face_cover_from_density AffineCap.density_input

/-- Corollary 2. Erdős #719 for sufficiently large ranks and every order. -/
theorem erdos_719_large_rank :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  exact erdos_719_from_density AffineCap.density_input

end SuperSauer
