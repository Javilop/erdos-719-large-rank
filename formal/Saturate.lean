import Dyadic

/- Truncation by capacity. No size assumption on the initial family. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable {R P Y Z R' P' : Family α}

theorem card_load {d : ℝ} (I : Family α) (hq : 0 ≤ q)
    (hi : ∀ A ∈ I, d ≤ degree M B q A)
    (hB : ∀ X ∈ B, (I.filter (fun A => A ⊆ X)).card ≤ k) :
    (I.card:ℝ)*d ≤ k * weight M B q := by
  calc
    _ = ∑ _ ∈ I, d := by simp
    _ ≤ ∑ A ∈ I, degree M B q A := sum_le_sum hi
    _ = ∑ A ∈ I, ∑ X ∈ B, (if A ⊆ X then wt M q X else 0) := by
      simp only [degree,through,weight,sum_filter]
    _ = ∑ X ∈ B, ∑ A ∈ I, (if A ⊆ X then wt M q X else 0) := sum_comm
    _ ≤ ∑ X ∈ B, k * wt M q X := by
      apply sum_le_sum
      intro X hx
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB X hx) (wt_nonneg _ hq _)
    _ = _ := (mul_sum _ _ _).symm

theorem degree_add (M B : Family α) (A : Finset α) (h : T ∉ B) :
    degree M (insert T B) q A = degree M B q A + if A ⊆ T then wt M q T else 0 := by
  simp only [degree,weight,through,sum_filter,sum_insert h,add_comm]

theorem Light.bound_cheap (hB : Light r t M B) (g : Regime r t q L)
    (maxi : MaximalSize F M) (hm : 0 < M.card) (hF : B ⊆ F)
    (ha : 1 ≤ a) (hc : Cheap r t q L (a^(t-1)) a M B) :
    weight M B q < a^(t-1) * M.card := by
  by_contra! h
  have hm' : ((0:ℝ) < M.card) := by exact_mod_cast hm
  let z := weight M B q / M.card
  have he : weight M B q = z * M.card := (div_mul_cancel₀ _ hm'.ne').symm
  have hz : a^(t-1) ≤ z := (le_div_iff₀ hm').mpr h
  have sc : Scale q L z a (q/(L*a)) t :=
    ⟨(one_le_pow₀ ha).trans hz,ha,hz,rfl⟩
  have ht := g.tpos
  have hl : 0 < L := by linarith [g.bigL]
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rcases hB.heavy g sc maxi hm hF he with ⟨A,hA,hbig⟩|⟨A,hA,hn,hbig⟩
  · exact hbig.not_ge ((hc.reserve A hA).trans (by gcongr))
  · exact hbig.not_ge ((hc.buy A hA hn).trans (by gcongr))

theorem maximal_cheap (B M : Family α) (r t : ℕ) {q x L a : ℝ} (hx : 0 ≤ x)
    (hl : 0 ≤ L) (ha : 0 ≤ a) :
    ∃ Y ⊆ B, Cheap r t q L x a M Y ∧
      ∀ T ∈ B, T ∉ Y → ¬Cheap r t q L x a M (insert T Y) := by
  classical
  let E := B.powerset.filter (Cheap r t q L x a M)
  have he : ∅ ∈ E := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),⟨?_,?_⟩⟩
    · intro A _
      simp only [degree,weight,through,filter_empty,sum_empty]; positivity
    · intro A _ _
      simp only [degree,weight,through,filter_empty,sum_empty]; positivity
  obtain ⟨Y,hy,hmax⟩ := E.exists_max_image Finset.card ⟨_,he⟩
  obtain ⟨h0,h1⟩ := mem_filter.mp hy
  have sub := mem_powerset.mp h0
  refine ⟨Y,sub,h1,?_⟩
  intro T ht hn hh
  have := hmax (insert T Y) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ht sub),hh⟩)
  rw [card_insert_of_notMem hn] at this
  omega

end SuperSauer
