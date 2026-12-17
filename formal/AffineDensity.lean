import AffineAll
import Transfer

/- The exact input to the transfer theorem, now without a hypothesis. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap

theorem density_input : DensityInput := by
  intro δ hd hsmall
  let ε := δ/8
  have he : 0 < ε := by unfold ε; positivity
  have small : ε ≤ 1/16 := by unfold ε; linarith
  obtain ⟨U,hU⟩ := exists_nat_gt (1/ε^3)
  have hp : (0:ℝ) < U := lt_trans (by positivity) hU
  have h : 0 < U := by exact_mod_cast hp
  have hu : 1 ≤ ε^3*U := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hU.le
  obtain ⟨T,hT⟩ := exists_nat_gt (12*(U:ℝ)/ε)
  refine ⟨T+3*U,?_⟩
  intro t r ht hr n
  have lim : 12*(U:ℝ) ≤ ε*t := by
    rw [mul_comm ε,← div_le_iff₀ he]
    exact hT.le.trans (by exact_mod_cast (show T ≤ t by omega))
  have a := affine_all he small h hu lim (by omega) (room (by omega) hr) n
  rwa [show 8*ε = δ by unfold ε; ring] at a

end SuperSauer.AffineCap
