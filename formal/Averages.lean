import Reduction

/- Elementary uniform averages over finite choices. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
open scoped Classical
variable {Ω Γ J : Type*} [Fintype Ω] [Fintype Γ] [Nonempty Ω] [Nonempty Γ]

def flag (P : Prop) : ℝ := if P then 1 else 0
def av (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω
def pr (P : Ω → Prop) : ℝ := av (fun x => flag (P x))

theorem flag_pos (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_le {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases a : P
  · simp [flag,a,h a]
  simpa [flag,a] using flag_pos Q

omit [Nonempty Ω] in
theorem av_mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)
omit [Nonempty Ω] in
theorem pr_mono {P Q : Ω → Prop} (h : ∀ i, P i → Q i) : pr P ≤ pr Q :=
  av_mono (fun i => flag_le (h i))

theorem av_const (x : ℝ) : av (fun _ : Ω => x) = x := by
  have hp : (Fintype.card Ω:ℝ) ≠ 0 := by positivity
  simp [av,mul_div_cancel_left₀ x hp]

omit [Nonempty Ω] in
theorem av_add (f g : Ω → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp only [av,sum_add_distrib,add_div]
omit [Nonempty Ω] in
theorem av_sub (f g : Ω → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp only [av,sum_sub_distrib,sub_div]
omit [Nonempty Ω] in
theorem av_mul (c : ℝ) (f : Ω → ℝ) : av (fun i => c * f i) = c * av f := by
  simp only [av,← mul_sum,mul_div_assoc]
omit [Nonempty Ω] in
theorem av_sum (S : Finset J) (f : J → Ω → ℝ) :
    av (fun i => ∑ j ∈ S, f j i) = ∑ j ∈ S, av (f j) := by
  simp only [av,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
omit [Nonempty Ω] [Nonempty Γ] in
theorem av_equiv (e : Ω ≃ Γ) (f : Γ → ℝ) : av (fun i => f (e i)) = av f := by
  rw [av,av,e.sum_comp,Fintype.card_congr e]

theorem pr_not (P : Ω → Prop) : pr (fun x => ¬ P x) = 1 - pr P := by
  have eq (x : Ω) : flag (¬ P x) = 1 - flag (P x) := by
    by_cases h : P x <;> simp [flag,h]
  simp only [pr,eq,av_sub,av_const]

omit [Nonempty Ω] in
theorem pr_union (S : Finset J) (P : J → Ω → Prop) :
    pr (fun x => ∃ j ∈ S, P j x) ≤ ∑ j ∈ S, pr (P j) := by
  unfold pr
  rw [← av_sum S (fun j i => flag (P j i))]
  apply av_mono
  intro i
  by_cases h : ∃ j ∈ S, P j i
  · obtain ⟨j,hj,hp⟩ := h
    exact (flag_le (fun _ => hp)).trans
      (single_le_sum (f:=fun j => flag (P j i)) (fun _ _ => flag_pos _) hj)
  · rw [flag,if_neg h]
    exact sum_nonneg fun _ _ => flag_pos _

theorem pr_uniform (f : Ω → Γ) (v : Γ)
    (move : ∀ w : Γ, ∃ e : Equiv.Perm Ω, ∀ i, (f (e i) = w ↔ f i = v)) :
    pr (fun i => f i = v) = 1 / Fintype.card Γ := by
  have h (w : Γ) : pr (fun i => f i = w) = pr (fun i => f i = v) := by
    obtain ⟨e,he⟩ := move w
    unfold pr
    rw [← av_equiv e (fun i => flag (f i = w))]
    simp only [he]
  have sum : (∑ w, pr (fun i => f i = w)) = 1 := by
    unfold pr
    rw [← av_sum univ (fun w i => flag (f i = w))]
    simp [flag,av_const]
  simp only [h,sum_const,card_univ,nsmul_eq_mul] at sum
  exact (eq_div_iff (by positivity : (Fintype.card Γ:ℝ) ≠ 0)).mpr
    ((mul_comm _ _).trans sum)

theorem choose_avg (f : Ω → ℝ) : ∃ i, av f ≤ f i := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,(av_mono (g:=fun _ => f x) (fun i => hx i (mem_univ _))).trans_eq (av_const _)⟩

theorem retain (B : Finset J) (P : J → Ω → Prop) {p : ℝ}
    (h : ∀ j ∈ B, p ≤ pr (P j)) :
    ∃ x : Ω, ∃ D ⊆ B, (∀ j ∈ D, P j x) ∧ p * B.card ≤ (D.card:ℝ) := by
  obtain ⟨x,hx⟩ := choose_avg (fun x => ∑ j ∈ B, flag (P j x))
  refine ⟨x,B.filter (fun j => P j x),filter_subset _ _,fun _ hj => (mem_filter.mp hj).2,?_⟩
  have s : p * B.card ≤ ∑ j ∈ B, pr (P j) := by
    simpa [mul_comm] using sum_le_sum (s:=B) h
  rw [av_sum B (fun j i => flag (P j i))] at hx
  simpa [flag] using s.trans hx

end SuperSauer.AffineCap
