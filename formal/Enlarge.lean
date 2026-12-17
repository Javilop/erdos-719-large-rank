import Blow
import Reduction

/- Pass from a fixed auxiliary ground set to every finite ground set. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {r t N n : ℕ} {ρ ε : ℝ}

theorem rename {G : Family (Fin N)} {A : Finset (Fin N)}
    (hu : Uniform r G) (ha : A.card = r)
    (hd : ρ * (N.choose r:ℝ) ≤ G.card) :
    ρ ≤ pr (fun σ : Equiv.Perm (Fin N) => A.map σ.toEmbedding ∈ G) := by
  apply (marginal hu ha (p:=ρ) (by simpa using hd)).trans_eq
  simp only [joint,chance,mem_singleton,forall_eq,pr,av,flag,← mul_sum,div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  refine sum_congr rfl ?_
  intro σ _
  by_cases a : A.map σ.toEmbedding ∈ G <;> simp [a]

theorem enlarge [NeZero N] (ht : 2 ≤ t) (hρ : 0 ≤ ρ)
    (hr : (r:ℝ)^2/N ≤ ε) (cap : DenseCap r t N ρ) :
    DenseCap r t n (ρ*(1-ε)) := by
  obtain ⟨G,hu,hc,hd⟩ := cap
  let B := (univ : Finset (Fin n)).powersetCard r
  have hB : Uniform r B := fun _ h => (mem_powersetCard.mp h).2
  have avail (T) (hT : T ∈ B) :
      1-ε ≤ pr (fun f : Fin n → Fin N => Set.InjOn f (↑T : Set (Fin n))) := by
    have d := (label_bad (N:=N) (hB T hT)).trans hr
    rw [pr_not (fun f : Fin n → Fin N => Set.InjOn f (↑T : Set (Fin n)))] at d
    linarith
  obtain ⟨f,C,cs,inj,lo⟩ := retain B
    (fun T (f : Fin n → Fin N) => Set.InjOn f (↑T : Set (Fin n))) avail
  have prob (T) (htc : T ∈ C) :
      ρ ≤ pr (fun σ : Equiv.Perm (Fin N) => (T.image f).map σ.toEmbedding ∈ G) :=
    rename hu ((card_image_iff.mpr (inj T htc)).trans (hB T (cs htc))) hd
  obtain ⟨σ,H,hs,inside,d⟩ := retain C
    (fun T (σ : Equiv.Perm (Fin N)) => (T.image f).map σ.toEmbedding ∈ G) prob
  refine ⟨H,fun A ha => hB A (cs (hs ha)), lift_cap hc ht (σ ∘ f) ?_ ?_,?_⟩
  · intro A ha i hi j hj e
    exact inj A (hs ha) hi hj (σ.injective e)
  · intro A ha
    rw [← image_image]
    have w := inside A ha
    rw [map_eq_image] at w
    exact w
  · rw [mul_assoc]
    have w := (mul_le_mul_of_nonneg_left lo hρ).trans d
    simpa [B,card_powersetCard] using w

theorem lower_density {p q : ℝ} (g : DenseCap r t n p) (e : q ≤ p) :
    DenseCap r t n q := by
  obtain ⟨G,h,c,d⟩ := g
  exact ⟨G,h,c,(mul_le_mul_of_nonneg_right e (by positivity)).trans d⟩

end SuperSauer.AffineCap
