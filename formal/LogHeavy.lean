import Shared
import DisjointCosts

/- Lemma 4 of the supplement. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

theorem heavy (hB : Light r t M B) (g : Range r t q L)
    (h : Scale q L x a s t) (maximal : MaximalSize F M) (hm : 0 < M.card) (hF : B ⊆ F)
    (hx : weight M B q = x * M.card) :
    (∃ A ∈ base r M, x/(32*boost t*t) < degree M B q A) ∨
    (∃ A : Finset α, A.card = r ∧ A ∉ base r M ∧ x*L*a/16 < degree M B q A) := by
  classical
  by_contra! hbad
  have cheap : Limits r t q L x a M B := ⟨hbad.1,hbad.2⟩
  have cb : ∀ b ∈ B, aux M t x s L a b ∈ Set.Icc (0:ℝ) 1 :=
    fun b hb => ⟨(g.ticket_pos h _).le,(g.ticket_cap h (hB.high b hb)).trans g.single⟩
  obtain ⟨S,hS,I,hI,big,nbr,ind⟩ := graph_extraction M B (contacts M)
    (badEdges M B) (edges M B) s (aux M t x s L a) g.two hB.outside
    (fun _ _ => contact_sub _ _) (fun _ _ => (filter_subset _ _).trans (filter_subset _ _))
    (clean M B) hm (g.spos h) ((g.sle h).trans g.qle) cb (g.total h M B hx)
    (fun _ hb => shared_cost hB g h hb cheap)
    (fun _ hb => degree_cost hB g h hb cheap)
    (fun _ hb => all_triangles hB g h hb cheap)
  apply (not_lt_of_ge (replace_bound maximal hS (hI.trans hF) _ nbr)) big
  intro X hx Y hy ht
  by_contra ne
  have hy' := mem_adj.mpr ⟨hI hy,Ne.symm ne,ht⟩
  obtain ⟨w,z⟩ := ind X hx Y hy
  by_cases hz : (common M X Y).card = 0
  · exact z (mem_filter.mpr ⟨hy',hz⟩)
  exact w (mem_filter.mpr ⟨hy',hz⟩)

end SuperSauer.LogGain
