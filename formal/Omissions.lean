import Interpolate

/- Two possible coefficients at the extra column. For each coefficient,
at most h different omissions can give the same interpolation. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {K I V : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  {A T U : Finset I} {i j : I} {r h : ℕ} {a : V} {d z : K} {X : I → V} {Y : I → W K}

def fibre (K : Type*) [Field K] (B : Family I) (b : Finset I → I → K) (j : I) (q : K) :
    Family I := by
  classical
  exact B.filter (fun A => b A j = q)

open scoped Classical in
theorem padded_zeros (ht : T ⊆ U) (len : T.card + 1 = U.card)
    (c : ↥T → K) (hc : ZeroFew h c) :
    (U.filter (fun i => padded T c i = 0)).card ≤ h := by
  classical
  have equ : (T.filter (fun i => padded T c i = 0)).card =
      (univ.filter (fun i : ↥T => c i = 0)).card := by
    symm
    apply card_bij (fun i _ => i.1)
    · intro i hi
      exact mem_filter.mpr ⟨i.2,by simpa [padded,i.2] using (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h' => Subtype.ext h'
    · intro j hj
      obtain ⟨h0,h1⟩ := mem_filter.mp hj
      exact ⟨⟨j,h0⟩,mem_filter.mpr ⟨mem_univ _,by simpa [padded,h0] using h1⟩,rfl⟩
  have sub : U.filter (fun i => padded T c i = 0) ⊆
      T.filter (fun i => padded T c i = 0) ∪ (U \ T) := by
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    by_cases h : i ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨h,he⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi',h⟩)
  have he := (card_le_card sub).trans (card_union_le _ _)
  rw [equ,card_sdiff_of_subset ht] at he
  have hc' : (univ.filter (fun i : ↥T => c i = 0)).card < h := hc
  omega

theorem fibre_bound {B : Family I} (hA : Bij K A X) (hi : i ∉ A)
    (len : A.card = r) (sub : B ⊆ (insert i A).powersetCard r)
    (b : Finset I → I → K)
    (form : ∀ T ∈ B, ∃ c : ↥T → K, b T = padded T c ∧
        lin K T X c = a ∧ ZeroFew h c) (u : K) :
    (fibre K B b i u).card ≤ h := by
  classical
  let U := insert i A
  have hu : U.card = r+1 := by rw [show U = insert i A from rfl,card_insert_of_notMem hi,len]
  by_cases ne : (fibre K B b i u).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨T,hT⟩ := ne
  obtain ⟨ht,ht'⟩ := mem_filter.mp hT
  obtain ⟨c,eq,hc,z⟩ := form T ht
  obtain ⟨h0,h1⟩ := mem_powersetCard.mp (sub ht)
  let Z := U.filter (fun j => padded T c j = 0)
  have hz : Z.card ≤ h := padded_zeros h0 (by rw [h1];exact hu.symm) c z
  have inc : fibre K B b i u ⊆ Z.image (fun j => U.erase j) := by
    intro D hD
    obtain ⟨hd,hd'⟩ := mem_filter.mp hD
    obtain ⟨d,eq',he,_⟩ := form D hd
    obtain ⟨j,hj,hj'⟩ := single_omission hu (sub hd)
    have read : readAt U X (b T) = readAt U X (b D) := by
      rw [eq,eq',read_pad h0,read_pad (mem_powersetCard.mp (sub hd)).1,hc,he]
    have same := same_read hA hi read (ht'.trans hd'.symm) j hj
    rw [eq,eq'] at same
    have nj : j ∉ D := by rw [hj']; simp
    have eqz : padded T c j = 0 := same.trans (by simp [padded,nj])
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,eqz⟩,hj'.symm⟩
  exact (card_le_card inc).trans (card_image_le.trans hz)

end SuperSauer.AffineCap
