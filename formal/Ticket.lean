import LogRange

/- Coin normalization and the worst-case individual probability. -/
set_option autoImplicit false
noncomputable section
namespace SuperSauer.LogGain
variable {r t : ℕ} {q L x a s : ℝ}

def ticket (t : ℕ) (x s L a : ℝ) (b : ℕ) := (boost t*s/x)*(L*a)^b

namespace Range
variable (g : Range r t q L) (h : Scale q L x a s t)

include g h in
theorem spos : 0 < s := by
  rw [h.eq]
  exact div_pos g.qpos (mul_pos (by linarith [g.bigL]) h.apos)
include g h in
theorem sle : s ≤ q := by
  rw [h.eq]
  exact div_le_self g.qpos.le (one_le_mul_of_one_le_of_one_le (by linarith [g.bigL]) h.one)
include g h in
theorem norm : s * (L*a) = q := by
  rw [h.eq,div_mul_cancel₀ _ (mul_pos (show 0 < L by linarith [g.bigL]) h.apos).ne']

include g in
theorem ticket_scale :
    (boost t:ℝ)*q*L^(t-1) ≤ (t:ℝ)/(L*growth t) := by
  have ht' := g.two
  have hg : 0 < growth t := by unfold growth; positivity
  have hl : 0 < L := by linarith [g.bigL]
  have z : ((boost t:ℝ)*L^(t-1))*(L*growth t) ≤ (r:ℝ)+1 := by
    have e : L^(t-1)*L=L^t := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have l : L^t = growth t^12 := by
      unfold growth
      rw [g.scale,show (4096:ℝ) = 2^12 by norm_num,← pow_mul,← pow_mul,Nat.mul_comm]
    calc
      _ = (boost t:ℝ)*(L^(t-1)*L)*growth t := by ring
      _ = growth t^16 := by rw [e,l,boost_eq]; ring
      _ ≤ _ := g.size
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((boost t:ℝ)*L^(t-1))*(L*growth t)*q := by ring
    _ ≤ ((r:ℝ)+1)*q := mul_le_mul_of_nonneg_right z g.qpos.le
    _ = _ := by rw [g.rate,mul_div_cancel₀ _ (by positivity)]

include g h in
theorem ticket_cap {b : ℕ} (hb : b ≤ t) :
    ticket t x s L a b ≤ (t:ℝ)/(L*growth t) := by
  have hl : 1 ≤ L := by linarith [g.bigL]
  have hx := h.xpos
  have ha := h.apos
  have hs := g.spos h
  have hq := g.qpos
  have lab : 1 ≤ L*a := one_le_mul_of_one_le_of_one_le hl h.one
  have e : (L*a)^t = (L*a)^(t-1) * (L*a) := by
    rw [← pow_succ, Nat.sub_add_cancel (by have := g.two; omega)]
  calc
    _ ≤ (boost t*s/x) * (L*a)^t := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ lab hb)
      (by positivity)
    _ = ((boost t:ℝ)*q*L^(t-1))*(a^(t-1)/x) := by
      rw [e,mul_pow,← g.norm h]; ring
    _ ≤ (boost t:ℝ)*q*L^(t-1) := mul_le_of_le_one_right (by positivity)
      ((div_le_iff₀ hx).mpr (by simpa using h.ok))
    _ ≤ _ := g.ticket_scale

include g h in
theorem ticket_pos (b : ℕ) : 0 < ticket t x s L a b := by
  have hl : 0 < L := by linarith [g.bigL]
  have hx := h.xpos
  have ha := h.apos
  have hs := g.spos h
  have hn := boost_pos t
  unfold ticket
  positivity

end Range
end SuperSauer.LogGain
