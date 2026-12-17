import AffineAll
import CutBudget

/- An explicit cap for t = 64d and r at least the fifth power of t. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
open SuperSauer.AffineCap
variable {d r t : ℕ}

theorem fixed_density (ht : 64 ≤ t) (hd : t = 64*d) (hr : t^5 ≤ r) (n : ℕ) :
    DenseCap r t n (explicitRate d r) := by
  have ht' : 3 ≤ t := by omega
  have ht6 : 3*6 ≤ t := by omega
  have tp : 0 < t := by omega
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨l,hl,lo,hi⟩ := size_field (by decide : 0 < 6) (start_size ht' hr ht6).1
  let q := 3^l
  have hq : 0 < q := by unfold q; positivity
  have hx : (6:ℝ) ≤ (r:ℝ)/q := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    unfold q
    exact_mod_cast lo
  have hy : (r:ℝ)/q < 18 := by
    rw [div_lt_iff₀ (by positivity)]
    have w : 3*q*6 = 18*q := by ring
    exact_mod_cast (show r < 18*q by rw [← w]; exact hi)
  obtain ⟨h,u,ε,he,small,et,hcap,htail,tail,good⟩ :=
    cut_data (by exact_mod_cast ht : (64:ℝ) ≤ t) hx hy
  obtain ⟨rank,outside,_⟩ := field_losses ht' hr ht6 hi et
  have rich := cube_rich hl (rfl : q = 3^l) he rank outside htail tail
  have pos : 0 ≤ (1-3*ε)/(q:ℝ) :=
    div_nonneg (by linarith) (by positivity)
  have size : 2*h*(u*d) ≤ t := by rw [← mul_assoc,hcap,hd]
  have payoff := enough rp good (target_small ht hd hr)
  rw [← Nat.cast_mul] at payoff
  have base := rich_dense rich pos size payoff
  have loss : (r:ℝ)^2/((r^2*t:ℕ):ℝ) ≤ 1/(t:ℝ) := by
    push_cast
    field_simp
    exact le_rfl
  have nn : 0 ≤ target d r := by unfold target; positivity
  let : NeZero (r^2*t) := ⟨by positivity⟩
  exact lower_density (enlarge (by omega) nn loss base) (survives ht rp d)

end SuperSauer.LogGain
