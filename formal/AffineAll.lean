import CapRoom
import CapCut
import CapYield
import Enlarge
import FieldCap
import RepeatCap

/- Assemble the construction. All choices of parameters are independent of n. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {r t U : ℕ} {ε : ℝ}

theorem final_loss (he : 0 < ε) (small : ε ≤ 1/16) (hr : 0 < r) :
    required r t (8*ε) ≤ ((1-7*ε)*((t:ℝ)/(2*r)))*(1-ε) := by
  have a : 0 ≤ 1/2-8*ε := by linarith
  have b : 1/2-8*ε ≤ ((1-7*ε)*(1-ε))/2 := by nlinarith [sq_nonneg ε]
  calc
    _ ≤ (1/2-8*ε)*(t:ℝ)/r :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = (1/2-8*ε)*((t:ℝ)/r) := by ring
    _ ≤ ((1-7*ε)*(1-ε))/2*((t:ℝ)/r) := mul_le_mul_of_nonneg_right b (by positivity)
    _ = _ := by ring

theorem affine_all (he : 0 < ε) (small : ε ≤ 1/16) (hU : 0 < U)
    (hu : 1 ≤ ε^3*U) (lim : 12*(U:ℝ) ≤ ε*t) (ha : 3*U ≤ t)
    (hr : t^5 ≤ r) (n : ℕ) : DenseCap r t n (required r t (8*ε)) := by
  have ht : 3 ≤ t := by omega
  have tp : 0 < t := by omega
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have et : 1 ≤ ε*t := by
    have one : (1:ℝ) ≤ U := by exact_mod_cast hU
    linarith
  obtain ⟨leR,leR'⟩ := start_size ht hr ha
  obtain ⟨l,hl,lo,hi⟩ := size_field hU leR
  let q := 3^l
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨rank,outside,loss⟩ := field_losses ht hr ha hi et
  obtain ⟨h,hh,ht',tail,hi',left⟩ := available_cut he small hq hu lim lo hi
  have rich := cube_rich hl (rfl : q = 3^l) he.le rank outside ht' tail
  have pos : 0 ≤ (1-3*ε)/(q:ℝ) :=
    div_nonneg (by linarith) (by positivity)
  let u := t/(2*h)
  let ρ := (1-7*ε)*((t:ℝ)/(2*r))
  obtain ⟨ok,low⟩ := round_count hh (rfl : u = t/(2*h)) left
  obtain ⟨nn,le⟩ := density_size he small (by positivity : 0 < (r:ℝ))
    (by positivity : 0 ≤ (t:ℝ)) (by exact_mod_cast leR') et
  have y : ρ ≤ (u:ℝ)*((1-3*ε)/q)*(1-ρ) :=
    many_yield he small (by positivity) (by positivity) (by positivity) (by positivity)
      low hi' rfl le
  have base := rich_dense rich pos ok y
  let : NeZero (r^2*t) := ⟨by positivity⟩
  exact lower_density (enlarge (by omega) nn loss base) (final_loss he small rp)

end SuperSauer.AffineCap
