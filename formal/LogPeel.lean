import LogHeavy
import Peel

/- Reserve and purchase charges per dyadic level. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.LogGain
variable {α : Type*} [DecidableEq α] {F M B : Family α} {U V C D A T : Finset α}
    {r k t : ℕ}
variable {q L x a s : ℝ}

theorem choose_face (hB : Light r t M B) (g : Range r t q L)
    (maxi : MaximalSize F M) (hm : 0 < M.card) (hF : B ⊆ F)
    {d : ℝ} (hd : 1 ≤ d) (ha : 1 ≤ a) (ha' : a^(t-1) ≤ d)
    (hx : d * M.card ≤ weight M B q) :
    ∃ Y R P : Family α, Y ⊂ B ∧ Peel r M B Y R P ∧
      R.card * (d/(32*boost t*t)) + P.card * (d*L*a/16) + weight M Y q ≤ weight M B q := by
  have hm' : (0:ℝ) < M.card := by exact_mod_cast hm
  let x := weight M B q / M.card
  have hdx : d ≤ x := (le_div_iff₀ hm').mpr hx
  have he : weight M B q = x * M.card := (div_mul_cancel₀ _ hm'.ne').symm
  have h : Scale q L x a (q/(L*a)) t := ⟨hd.trans hdx,ha,ha'.trans hdx,rfl⟩
  have hl : 0 < L := by linarith [g.bigL]
  have ht := g.tpos
  have hap := boost_pos t
  have h0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have sub (A : Finset α) : through B A ⊆ B := filter_subset _ _
  have lt (A : Finset α) (hz : 0 < degree M B q A) : B \ through B A ⊂ B := by
    refine sdiff_ssubset (sub A) (nonempty_iff_ne_empty.mpr ?_)
    intro e
    simp [degree,weight,e] at hz
  have loss (A : Finset α) : weight M (B \ through B A) q + degree M B q A =
      weight M B q := sum_sdiff (sub A)
  have covers (A X : Finset α) (hx : X ∈ B) (hn : X ∉ B \ through B A) : A ⊆ X :=
    (mem_filter.mp (by_contra fun hh => hn (mem_sdiff.mpr ⟨hx,hh⟩) : X ∈ through B A)).2
  rcases heavy hB g h maxi hm hF he with ⟨A,hA,hdeg⟩|⟨A,ha0,_,hdeg⟩
  · have legal : d/(32*boost t*t) ≤ degree M B q A :=
      (div_le_div_of_nonneg_right hdx (by positivity)).trans hdeg.le
    refine ⟨_,{A},∅,lt A (lt_of_lt_of_le (by positivity) legal),
      ⟨sdiff_subset,singleton_subset_iff.mpr hA,by simp [Uniform],
       fun X hX hn => ⟨A,by simp,covers A X hX hn⟩⟩,?_⟩
    simp only [card_singleton,Nat.cast_one,one_mul,card_empty,Nat.cast_zero,zero_mul,add_zero]
    linarith only [loss A,legal]
  · have legal : d*L*a/16 ≤ degree M B q A := by
      apply le_trans _ hdeg.le
      gcongr
    refine ⟨_,∅,{A},lt A (lt_of_lt_of_le (by positivity) legal),
      ⟨sdiff_subset,empty_subset _,by simpa [Uniform] using ha0,
       fun X hX hn => ⟨A,by simp,covers A X hX hn⟩⟩,?_⟩
    simp only [card_singleton,Nat.cast_one,one_mul,card_empty,Nat.cast_zero,zero_mul,zero_add]
    linarith only [loss A,legal]

theorem reduce_level (g : Range r t q L) (maxi : MaximalSize F M)
    (hm : 0 < M.card) {d : ℝ} (hd : 1 ≤ d) (ha : 1 ≤ a) (ha' : a^(t-1) ≤ d)
    (hB : Light r t M B) (hF : B ⊆ F) :
    ∃ Y R P : Family α, Peel r M B Y R P ∧ weight M Y q < d * M.card ∧
      R.card * (d/(32*boost t*t)) + P.card * (d*L*a/16) + weight M Y q ≤ weight M B q := by
  have hl : 0 < L := by linarith [g.bigL]
  have ht := g.tpos
  have hap := boost_pos t
  have da : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have dd : 0 < d := lt_of_lt_of_le zero_lt_one hd
  induction B using Finset.strongInductionOn with
  | _ X ih =>
    by_cases small : weight M X q < d * M.card
    · exact ⟨X,∅,∅,Peel.nil _ _ _,small,by simp⟩
    obtain ⟨Y,R,P,lt,one,h1⟩ := choose_face hB g maxi hm hF hd ha ha' (le_of_not_gt small)
    obtain ⟨Z,R',P',two,hz,h2⟩ := ih Y lt (hB.sub one.sub) (one.sub.trans hF)
    refine ⟨Z,_,_,one.merge two,hz,?_⟩
    linarith only [h1,h2,union_price R R' (d:=d/(32*boost t*t)) (by positivity),
      union_price P P' (d:=d*L*a/16) (by positivity)]

end SuperSauer.LogGain
