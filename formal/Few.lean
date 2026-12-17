import FreeAt

/- Delete the neighbours of v. In a triangle-free graph this leaves
the free neighbours unchanged. This bounds the number of states with
few available choices by a multiple of the number containing v. -/
set_option autoImplicit false
open Finset
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {V : Finset α} {N : α → Finset α} {t : ℕ}

theorem few_states (G : TriangleFree V N) {v : α} (hv : v ∈ V) (ht : 0 < t) :
    ((states V N).filter (fun I => (available N v I).card < 2*t)).card ≤
      2^(2*t)*(atV V N v).card := by
  let base := (freeAt V N v).filter (fun K => (available N v K).card < 2*t)
  let ext (K : Finset α) := (available N v K).powerset.image (fun J => K ∪ J)
  have incl : (states V N).filter (fun I => (available N v I).card < 2*t) ⊆
      base.biUnion ext := by
    intro I hI
    obtain ⟨hs,hi⟩ := mem_filter.mp hI
    obtain ⟨iv,ind⟩ := mem_states.mp hs
    let K := I \ N v
    have sub : K ⊆ I := sdiff_subset
    have ok : K ∈ states V N := mem_states.mpr ⟨sub.trans iv,fun u hu =>
      Disjoint.mono_left sub (ind u (sub hu))⟩
    have eq : available N v K = available N v I := by
      ext u
      simp only [available,mem_filter]
      refine ⟨fun h => ⟨h.1,disjoint_left.mpr fun w hw he => ?_⟩,
        fun h => ⟨h.1,Disjoint.mono_left sub h.2⟩⟩
      have ha := disjoint_left.mp (G.flat v hv u h.1) he
      exact disjoint_left.mp h.2 (mem_sdiff.mpr ⟨hw,ha⟩) he
    have ub : K ∈ base :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨ok,disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2⟩,
        by rw [eq]; exact hi⟩
    refine mem_biUnion.mpr ⟨K,ub,mem_image.mpr ⟨I ∩ N v,mem_powerset.mpr ?_,
      sdiff_union_inter I (N v)⟩⟩
    intro w hw
    rw [eq]
    exact mem_filter.mpr ⟨(mem_inter.mp hw).2,ind w (mem_inter.mp hw).1⟩
  have b : base.card ≤ 2*(atV V N v).card :=
    (card_filter_le _ _).trans (freely G hv)
  calc
    _ ≤ ∑ K ∈ base, (ext K).card := (card_le_card incl).trans card_biUnion_le
    _ ≤ ∑ _ ∈ base, 2^(2*t-1) := by
      refine sum_le_sum fun K hK => card_image_le.trans ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.le_sub_one_of_lt (mem_filter.mp hK).2)
    _ = base.card * 2^(2*t-1) := by simp
    _ ≤ 2*(atV V N v).card * 2^(2*t-1) := Nat.mul_le_mul_right _ b
    _ = _ := by
      have e : 2^(2*t) = 2^(2*t-1) * (2:ℕ) := by
        simpa [show 2*t-1+1 = 2*t by omega] using (pow_succ (2:ℕ) (2*t-1))
      rw [e]; ring

end SuperSauer.LogGain
