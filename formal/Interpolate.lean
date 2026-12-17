import Paraboloid
import Mathlib.LinearAlgebra.Pi

/- A marked face is a basis upstairs whose interpolated value is on a
specified level. 'Clear' excludes collisions with one further column. -/
set_option autoImplicit false
open Finset Sauer
noncomputable section
namespace SuperSauer.AffineCap
variable {K I V : Type*} [Field K] [DecidableEq I] [AddCommGroup V] [Module K V]
  {A T U : Finset I} {i j : I} {r h : ℕ} {a : V} {d z : K} {X : I → V} {Y : I → W K}

def lin (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (A : Finset I) (X : I → V) : (↥A → K) →ₗ[K] V where
  toFun c := ∑ i : ↥A, c i • X i
  map_add' c b := by simp [add_smul,sum_add_distrib]
  map_smul' t c := by simp [smul_sum,mul_smul]

def padded (A : Finset I) (c : ↥A → K) (i : I) := if hi : i ∈ A then c ⟨i,hi⟩ else 0
def readAt (A : Finset I) (X : I → V) (b : I → K) := ∑ i ∈ A, b i • X i

omit [DecidableEq I] in
theorem lin_apply (A : Finset I) (X : I → V) (c : ↥A → K) :
    lin K A X c = ∑ i : ↥A, c i • X i := rfl

omit [DecidableEq I] in
theorem readAt_eq (A : Finset I) (X : I → V) (b : I → K) :
    readAt A X b = lin K A X (fun i => b i) :=
  (sum_coe_sort A (fun i => b i • X i)).symm

theorem read_pad (inc : T ⊆ U) (X : I → V) (c : ↥T → K) :
    readAt U X (padded T c) = lin K T X c := by
  have eq : readAt T X (padded T c) = readAt U X (padded T c) := by
    refine sum_subset inc fun i _ hi => ?_
    simp [padded,hi]
  rw [← eq,readAt_eq]
  congr 1
  funext i
  simp [padded,i.property]

def ZeroFew (h : ℕ) (c : ↥A → K) : Prop := by
  classical
  exact (univ.filter (fun i => c i = 0)).card < h

def Bij (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] (A : Finset I) (X : I → V) :=
  Function.Bijective (lin K A X)

def Clear (A : Finset I) (X : I → V) (Y : I → W K) :=
  ∀ i ∉ A, ∀ c : ↥A → K, lin K A X c = X i → lin K A Y c ≠ Y i

def Good (X : I → V) (Y : I → W K) (a : V) (h : ℕ) (d z : K) (T : Finset I) :=
  Bij K T X ∧ Clear T X Y ∧ ∃ c : ↥T → K,
    lin K T X c = a ∧ ZeroFew h c ∧ height d (lin K T Y c) = z

theorem same_read (hA : Bij K A X) (hi : i ∉ A) {b b' : I → K}
    (eq : readAt (insert i A) X b = readAt (insert i A) X b') (bi : b i = b' i) :
    ∀ j ∈ insert i A, b j = b' j := by
  have e : readAt A X b = readAt A X b' := by
    simp only [readAt,sum_insert hi,bi,add_right_inj] at eq
    exact eq
  rw [readAt_eq,readAt_eq] at e
  have ex := hA.1 e
  intro j hj
  rcases mem_insert.mp hj with rfl|hs
  · exact bi
  exact congrFun ex ⟨j,hs⟩

theorem line_formula (hA : Bij K A X) (hi : i ∉ A)
    {c e : ↥A → K} (ha : lin K A X c = a) (he : lin K A X e = X i)
    {b : I → K} (hb : readAt (insert i A) X b = a) (Y : I → W K) :
    readAt (insert i A) Y b = lin K A Y c + b i • (Y i - lin K A Y e) := by
  have e' : (fun j : ↥A => b j.val) = c - b i • e := by
    apply hA.1
    rw [map_sub,map_smul,ha,he,← readAt_eq]
    change (∑ j ∈ A, b j • X j) = _
    simp only [readAt,sum_insert hi] at hb
    exact eq_sub_of_add_eq' hb
  have eq : readAt (insert i A) Y b = b i • Y i + readAt A Y b :=
    sum_insert hi
  rw [eq,readAt_eq,e',map_sub,map_smul,smul_sub]
  abel

end SuperSauer.AffineCap
