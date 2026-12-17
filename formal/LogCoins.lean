import Johnson
import Ticket
import GraphExtraction

/- Probabilities for the weighted sample in the logarithmic regime. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

structure Limits (r t : ℕ) (q L x a : ℝ) (M B : Family α) : Prop where
  reserve : ∀ A ∈ base r M, degree M B q A ≤ x/(32*boost t*t)
  buy : ∀ A : Finset α, A.card = r → A ∉ base r M → degree M B q A ≤ x*L*a/16

def aux (M : Family α) (t : ℕ) (x s L a : ℝ) (U : Finset α) :=
  ticket t x s L a (contacts M U).card

def pi (M : Family α) (t : ℕ) (x s L a : ℝ) :=
  val (contacts M) s (aux M t x s L a)

def changeRate (M : Family α) (t : ℕ) (x s L a : ℝ) :=
  cond (contacts M) s (aux M t x s L a)

namespace Range
variable (g : Range r t q L) (h : Scale q L x a s t)
include g h

theorem positive (M : Family α) (X : Finset α) : 0 ≤ pi M t x s L a X :=
  mul_nonneg (pow_nonneg (g.spos h).le _) (g.ticket_pos h _).le

theorem cond_nn (M : Family α) (T X : Finset α) : 0 ≤ changeRate M t x s L a T X :=
  mul_nonneg (pow_nonneg (g.spos h).le _) (g.ticket_pos h _).le

theorem cond_high (M : Family α) (T X : Finset α) (ht : (contacts M X).card ≤ t) :
    changeRate M t x s L a T X ≤ (t:ℝ)/(L*growth t) :=
  (mul_le_of_le_one_left (g.ticket_pos h _).le
    (pow_le_one₀ (g.spos h).le ((g.sle h).trans g.qle))).trans (g.ticket_cap h ht)

theorem score (M : Family α) (X : Finset α) :
    pi M t x s L a X = boost t*s/x * wt M q X := by
  unfold pi val aux ticket wt
  rw [← g.norm h,mul_pow]
  ring

theorem cond_one (hz : (common M T U).card = 1) :
    changeRate M t x s L a T U = boost t/x * wt M q U := by
  apply mul_right_cancel₀ (g.spos h).ne'
  have e : changeRate M t x s L a T U * s^(common M T U).card = pi M t x s L a U := by
    unfold changeRate cond pi val common
    rw [mul_right_comm, ← pow_add, inter_comm,card_sdiff_add_card_inter]
  rw [hz,pow_one] at e
  rw [e,g.score h]
  ring

theorem total (M B : Family α) (hx : weight M B q = x * M.card) :
    (∑ b ∈ B, pi M t x s L a b) = (boost t:ℝ) * (s * M.card) := by
  simp_rw [g.score h M,← mul_sum]
  change boost t*s/x * weight M B q = _
  rw [hx,← mul_assoc,div_mul_cancel₀ _ h.xpos.ne',mul_assoc]

end Range
end SuperSauer.LogGain
