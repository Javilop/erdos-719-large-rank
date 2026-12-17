import LogScale
import Estimate

/- Transfer from the local Turán density input to both statements.
   Both theorem signatures explicitly require the input 'DensityInput'. -/
set_option autoImplicit false
open Finset Filter Real Sauer
noncomputable section
namespace SuperSauer

/-- Sufficient part of the density input in Section 5. We only need parameters
tending to infinity far below r. The density is rounded down to
(1/2-δ) t/(r+1), on every finite ground set. -/
def DensityInput : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∃ N : ℕ, ∀ t r : ℕ, N ≤ t →
    (1024*t)^(t+2) ≤ r+1 → ∀ n : ℕ, DenseCap r t n (required r t δ)

theorem choose_marginal (source : DensityInput) {c : ℝ} (hc : 0 < c) (h4 : c < 1/4)
    (N : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ t : ℕ, ∃ L p : ℝ,
      Regime r t ((t:ℝ)/(r+1)) L ∧ 0 ≤ p ∧ (∀ n, DenseCap r t n p) ∧
        N ≤ t ∧ gain r ≤ t ∧ factor r t L p ≤ (r:ℝ)+1-c*t := by
  let δ := (1/4-c)/3
  have hd : 0 < δ := by unfold δ; linarith
  have h2 : δ ≤ 1/2 := by unfold δ; linarith
  let C := 1024 + 64/δ
  have hC : 1024 ≤ C := by unfold C; linarith [show 0 < 64/δ by positivity]
  have cost : 64 ≤ δ*C := by
    have := mul_div_cancel₀ (64:ℝ) hd.ne'
    unfold C
    linarith
  obtain ⟨m,hm⟩ := source δ hd h2
  obtain ⟨n,hn⟩ := exists_nat_gt (2/δ)
  filter_upwards [regime_eventually C (N+m+n) hC] with r hr
  obtain ⟨t,ht,_,hg,g⟩ := hr
  have ht' : 2 ≤ δ*t := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact hn.le.trans (by exact_mod_cast (show n ≤ t by omega))
  have rr : (1024*t)^(t+2) ≤ r+1 := by
    have b : (1024*(t:ℝ))^(t+2) ≤ (r:ℝ)+1 :=
      (pow_le_pow_left₀ (by positivity) g.scale _).trans g.rank
    exact_mod_cast b
  refine ⟨t,C*t,required r t δ,g,required_nonneg h2 r t,
    hm t r (by omega) rr,by omega,hg,?_⟩
  apply (factor_estimate g hC hd h2 cost ht').trans
  unfold δ
  exact le_of_eq (by ring)

/-- Theorem 1 from the density input. -/
theorem face_cover_from_density (source : DensityInput) :
    ∀ c : ℝ, 0 < c → c < 1/4 → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ (n : ℕ) (F M : Family (Fin n)), Uniform (r+1) F → MaximalSize F M →
      ∃ C : Family (Fin n), Uniform r C ∧ Covers F C ∧
        (C.card:ℝ) ≤ ((r:ℝ)+1-c*(log ((r:ℝ)+1) / log (log ((r:ℝ)+1)))) * M.card := by
  intro c hc h4
  obtain ⟨k,hk⟩ := eventually_atTop.mp (choose_marginal source hc h4 0)
  refine ⟨k,?_⟩
  intro r hr n F M hf hm
  obtain ⟨t,L,p,g,hp,cap,_,hg,fac⟩ := hk r hr
  obtain ⟨C,u,h,b⟩ := cover_of_cap g hp (cap n) F M hf hm
  exact ⟨C,u,h,b.trans (mul_le_mul_of_nonneg_right
    (fac.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hg hc.le) _)) (by positivity))⟩

/-- Corollary 2 from the density input. -/
theorem erdos_719_from_density (source : DensityInput) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (choose_marginal source (c:=1/8)
    (by norm_num) (by norm_num) 8)
  refine ⟨max 2 k,?_⟩
  intro r hr n H h
  obtain ⟨t,L,p,g,hp,cap,ht,_,fac⟩ := hk r (by omega)
  apply erdos_719_of_cap g hp (cap n) _ H h
  linarith [show 8 ≤ (t:ℝ) by exact_mod_cast ht]

end SuperSauer
