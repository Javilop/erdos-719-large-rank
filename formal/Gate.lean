import Omissions

/- The cap property. A simplex of projected columns has one free scalar.
An affine line on the lifted side meets a level at most twice. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {K I V : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  {A T U : Finset I} {i j : I} {r h : ℕ} {a : V} {d z : K} {X : I → V} {Y : I → W K}

theorem gate {B : Family I} (hA : Bij K A X) (cl : Clear A X Y)
    (hi : i ∉ A) (len : A.card = r) (sub : B ⊆ (insert i A).powersetCard r)
    (hd : ∀ u : K, u^2 ≠ d)
    (good : ∀ T ∈ B, Good X Y a h d z T) :
    B.card ≤ 2*h := by
  classical
  obtain ⟨c,hc⟩ := hA.2 a
  obtain ⟨e,he⟩ := hA.2 (X i)
  let v := lin K A Y c
  let w := Y i - lin K A Y e
  have hw : w ≠ 0 := sub_ne_zero.mpr (cl i hi e he).symm
  have exists_b (T : Finset I) (ht : T ∈ B) :
      ∃ b : I → K, (∃ c' : ↥T → K, b = padded T c' ∧ lin K T X c' = a ∧ ZeroFew h c') ∧
        height d (v + b i • w) = z := by
    obtain ⟨_,_,u,hu,low,hh⟩ := good T ht
    have inc := (mem_powersetCard.mp (sub ht)).1
    have hg : readAt (insert i A) X (padded T u) = a := (read_pad inc X u).trans hu
    refine ⟨padded T u,⟨u,rfl,hu,low⟩,?_⟩
    rw [show v + padded T u i • w = readAt (insert i A) Y (padded T u)
      from (line_formula hA hi hc he hg Y).symm,read_pad inc]
    exact hh
  choose! b hb eq using exists_b
  have bn (q : K) := fibre_bound hA hi len sub b hb q
  by_cases ne : B.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨T,ht⟩ := ne
  by_cases many : ∃ U ∈ B, b T i ≠ b U i
  case neg =>
    have inc : B ⊆ fibre K B b i (b T i) := by
      intro A ha
      exact mem_filter.mpr ⟨ha,of_not_not (fun hn => many ⟨A,ha,Ne.symm hn⟩)⟩
    exact (card_le_card inc).trans ((bn _).trans (by omega))
  obtain ⟨U,hu,hne⟩ := many
  have inc : B ⊆ fibre K B b i (b T i) ∪ fibre K B b i (b U i) := by
    intro D hD
    by_cases same : b T i = b D i
    · exact mem_union_left _ (mem_filter.mpr ⟨hD,same.symm⟩)
    have e' := line_two hd hw hne same ((eq T ht).trans (eq U hu).symm)
      ((eq T ht).trans (eq D hD).symm)
    exact mem_union_right _ (mem_filter.mpr ⟨hD,e'.symm⟩)
  rw [two_mul]
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add (bn _) (bn _)))

theorem cap_of_good {G : Family I} (hd : ∀ u : K, u^2 ≠ d)
    (good : ∀ T ∈ G, Good X Y a h d z T) : Cap r (2*h) G := by
  classical
  intro U hu
  let B := U.powersetCard r ∩ G
  by_cases ne : B.Nonempty
  case neg => change B.card ≤ _;simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨A,ha⟩ := ne
  obtain ⟨h1,h2⟩ := mem_inter.mp ha
  obtain ⟨hA,hcl,_⟩ := good A h2
  obtain ⟨inc,sz⟩ := mem_powersetCard.mp h1
  obtain ⟨i,hi,he⟩ := exists_eq_insert_iff.mpr ⟨inc,by omega⟩
  exact gate hA hcl hi sz (B:=B) (by rw [he]; exact inter_subset_left) hd
    (fun T ht => good T (mem_inter.mp ht).2)

end SuperSauer.AffineCap
