import Estimate

/- The required rank is much larger than the fifth power of the cap. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {r t q U : ℕ} {ε : ℝ}

theorem room (ht : 3 ≤ t) (h : (1024*t)^(t+2) ≤ r+1) : t^5 ≤ r := by
  have ha := Nat.pow_lt_pow_left (by omega : t < 1024*t) (by decide : 5 ≠ 0)
  have hc := Nat.pow_le_pow_right (by omega : 1024*t > 0) (by omega : 5 ≤ t+2)
  omega

theorem cube_loss {R Q T : ℝ} (ht : 1 ≤ T) (hq : 0 < Q) (hr : T^5 ≤ R)
    (hε : 1 ≤ ε*T) (hrq : R ≤ Q*T) : R^2*T / Q^3 ≤ ε := by
  have hp := lt_of_lt_of_le zero_lt_one ht
  have he : 0 < ε := pos_of_mul_pos_left (by linarith : 0 < ε*T) hp.le
  have hrp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have a : T^4 ≤ ε*R := calc
    T^4 ≤ T^4*(ε*T) := le_mul_of_one_le_right (by positivity) hε
    _ = ε*T^5 := by ring
    _ ≤ ε*R := by gcongr
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hrp
  calc
    _ = R^3*T := by ring
    _ ≤ (Q*T)^3*T := by gcongr
    _ = Q^3*T^4 := by ring
    _ ≤ Q^3*(ε*R) := by gcongr
    _ = _ := by ring

theorem start_size (ht : 3 ≤ t) (hr : t^5 ≤ r) (ha : 3*U ≤ t) :
    3*U ≤ r ∧ t^2 ≤ r :=
  ⟨le_trans ha (le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) t) hr),
   (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 5)).trans hr⟩

theorem field_losses (ht : 3 ≤ t) (hr : t^5 ≤ r) (ha : 3*U ≤ t)
    (hq : r < 3*q*U) (he : 1 ≤ ε*t) :
    1 / ((q:ℝ)-1) ≤ ε ∧ ((r^2*t:ℕ):ℝ) / (q:ℝ)^3 ≤ ε ∧
      (r:ℝ)^2 / ((r^2*t:ℕ):ℝ) ≤ ε := by
  have hrq : r < q*t := hq.trans_le (by
    rw [mul_right_comm, mul_comm (3*U)]
    exact Nat.mul_le_mul_left q ha)
  have tt := (start_size ht hr ha).2
  have qt : t < q := by
    by_contra! h
    exact (not_le_of_gt hrq) ((Nat.mul_le_mul_right _ h).trans (by simpa [sq] using tt))
  have a : (t:ℝ) ≤ q-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast qt
  have htp : 0 < t := by omega
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hqp : 0 < q := by omega
  have eh : 0 < ε := pos_of_mul_pos_left (by linarith : 0 < ε*t) (by positivity)
  have e : 1 / (t:ℝ) ≤ ε := (div_le_iff₀ (by positivity)).mpr he
  refine ⟨(one_div_le_one_div_of_le (by positivity : 0 < (t:ℝ)) a).trans e,?_,?_⟩
  · push_cast
    exact cube_loss (by exact_mod_cast (show 1 ≤ t by omega)) (by positivity)
      (by exact_mod_cast hr) he (by exact_mod_cast hrq.le)
  · push_cast
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (r:ℝ)^2 * (ε*t) := le_mul_of_one_le_right (by positivity) he
      _ = _ := by ring

end SuperSauer.AffineCap
