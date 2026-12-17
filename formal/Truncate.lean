import Saturate

/- A saturated subfamily bounds the weight before peeling begins. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}
variable {R P Y Z R' P' : Family α}

theorem degree_fault (g : Regime r t q L)
    (hc : Cheap r t q L x a M Y) (ne : T ∉ Y)
    (hn : ¬Cheap r t q L x a M (insert T Y)) (h : 2 ≤ x/(16*t))
    (h' : 2 ≤ x*L*a/(16*t)) :
    (∃ A ∈ base r M, A ⊆ T ∧ x/(16*t)/2 ≤ degree M Y q A) ∨
    (∃ A ∈ T.powersetCard r, A ∉ base r M ∧ x*L*a/(16*t)/2 ≤ degree M Y q A) := by
  have hw : wt M q T ≤ 1 := pow_le_one₀ g.qpos.le g.qle
  by_contra! hbad
  apply hn
  constructor
  · intro A hA
    rw [degree_add _ _ _ ne]
    split_ifs with hh
    · linarith only [h,hw,hbad.1 A hA hh]
    · simpa using hc.reserve A hA
  · intro A hA ho
    rw [degree_add _ _ _ ne]
    split_ifs with hh
    · linarith only [h',hw,hbad.2 A (mem_powersetCard.mpr ⟨hh,hA⟩) ho]
    · simpa using hc.buy A hA ho

theorem Light.truncate (hB : Light r t M B) (g : Regime r t q L)
    (maxi : MaximalSize F M) (hm : 0 < M.card) (hF : B ⊆ F) :
    ∃ Y R P : Family α, Peel r M B Y R P ∧
       weight M Y q < ((r:ℝ)+1)^(t-1) * M.card ∧
       (R.card:ℝ) ≤ 32*(t:ℝ)^2 * M.card ∧
       (P.card:ℝ) ≤ 32*t*M.card/L := by
  classical
  let a := (r:ℝ)+1
  let x := a^(t-1)
  have ha : 1 ≤ a := by unfold a; simp
  have hx : a ≤ x := le_self_pow₀ ha (by have := g.two; omega)
  have hp : 0 < x := by linarith only [hx,ha]
  have hl : 0 < L := by linarith [g.bigL]
  have ht := g.tpos
  have ha' : 0 < a := by linarith only [ha]
  obtain ⟨Y,sub,cheap,add⟩ := maximal_cheap (q:=q) B M r t hp.le hl.le ha'.le
  have light := hB.sub sub
  have small := light.bound_cheap g maxi hm (sub.trans hF) ha cheap
  let R := (base r M).filter (fun A => x/(16*t)/2 ≤ degree M Y q A)
  let P := (base r B \ base r M).filter (fun A => x*L*a/(16*t)/2 ≤ degree M Y q A)
  have subR : R ⊆ base r M := filter_subset _ _
  have subP (A) (ha : A ∈ P) := mem_sdiff.mp (mem_filter.mp ha).1
  have rsize : Uniform r P := by
    intro A hA
    obtain ⟨_,_,_,hc⟩ := mem_base.mp (subP A hA).1
    exact hc
  refine ⟨Y,R,P,⟨sub,subR,rsize,?_⟩,small,?_,?_⟩
  · intro T hT hn
    have d : 2 ≤ x/(16*t) := by
      rw [le_div_iff₀ (by positivity)]
      unfold a at hx
      linarith only [g.big,hx,ht]
    have d' : 2 ≤ x*L*a/(16*t) := by
      apply d.trans
      have hh := g.bigL
      exact div_le_div_of_nonneg_right
        ((le_mul_of_one_le_right hp.le (by linarith only [hh] : 1 ≤ L)).trans
        (le_mul_of_one_le_right (mul_nonneg hp.le hl.le) ha)) (by positivity)
    rcases degree_fault g cheap hn (add T hT hn) d d' with ⟨A,hA,hAT,hh⟩|⟨A,hA,ho,hh⟩
    · exact ⟨A,mem_union_left _ (mem_filter.mpr ⟨hA,hh⟩),hAT⟩
    · exact ⟨A,mem_union_right _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨T,hT,hA⟩,ho⟩,hh⟩),(mem_powersetCard.mp hA).1⟩
  · have card (X) (hX : X ∈ Y) : (R.filter (fun A => A ⊆ X)).card ≤ t := by
      have inc : R.filter (fun A => A ⊆ X) ⊆ basePart r M X := by
        intro A hA
        obtain ⟨hR,hx⟩ := mem_filter.mp hA
        obtain ⟨_,_,_,hc⟩ := mem_base.mp (subR hR)
        exact mem_basePart.mpr ⟨hx,hc,subR hR⟩
      apply (card_le_card inc).trans
      rw [basePart_size light.centres light.pack (light.size X hX) (light.outside X hX)]
      exact light.high X hX
    have h := (card_load (M:=M) R g.qpos.le
      (d:=x/(16*t)/2) (fun _ h => (mem_filter.mp h).2) card).trans
        (mul_le_mul_of_nonneg_left small.le ht.le)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < x/(16*t)/2 by positivity)
    apply h.trans
    field_simp
    linarith
  · have card (X) (hX : X ∈ Y) : (P.filter (fun A => A ⊆ X)).card ≤ r+1 := by
      rw [← face_count (light.size X hX)]
      apply card_le_card
      intro A hA
      obtain ⟨hP,hx⟩ := mem_filter.mp hA
      exact mem_powersetCard.mpr ⟨hx,rsize A hP⟩
    have h := (card_load (M:=M) P g.qpos.le
      (d:=x*L*a/(16*t)/2) (fun _ h => (mem_filter.mp h).2) card).trans
        (mul_le_mul_of_nonneg_left small.le (by positivity))
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < x*L*a/(16*t)/2 by positivity)
    apply h.trans
    rw [Nat.cast_succ]
    change a * (x * M.card) ≤ _
    field_simp
    linarith

end SuperSauer
