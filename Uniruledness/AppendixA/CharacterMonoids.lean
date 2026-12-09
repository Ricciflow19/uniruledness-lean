import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Uniruledness.AppendixA

namespace Uniruledness.AppendixA

open scoped BigOperators

abbrev Character := Fin 3 → ℤ
abbrev MaximalChart := Fin 8

def rayPairing (i : Fin 6) : Character →+ ℤ where
  toFun m := (ray i).x * m 0 + (ray i).y * m 1 + (ray i).z * m 2
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply]
    ring

def chartTriple (i : MaximalChart) : FacetTriple :=
  maximalConeIndices[i.val]'(by
    have h : maximalConeIndices.length = 8 := by decide
    rw [h]
    exact i.isLt)

def chartFacet (i : MaximalChart) (j : Fin 3) : Fin 6 :=
  let (a, b, c) := chartTriple i
  ![a, b, c] j

def chartFacets (i : MaximalChart) : Finset (Fin 6) := Finset.univ.image (chartFacet i)

private def cross (a b : Ray) : Ray :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- Signed cofactors of the three inward normals of a maximal cone. -/
def dualCharacter (i : MaximalChart) (j : Fin 3) : Character :=
  let a := ray (chartFacet i 0)
  let b := ray (chartFacet i 1)
  let c := ray (chartFacet i 2)
  let d := (ConeGenerators.mk a b c).determinant
  let w : Ray := ![cross b c, cross c a, cross a b] j
  ![d * w.x, d * w.y, d * w.z]

theorem chartFacet_injective (i : MaximalChart) :
    Function.Injective (chartFacet i) := by
  fin_cases i <;> decide

theorem dualCharacter_pairing (i : MaximalChart) (j k : Fin 3) :
    rayPairing (chartFacet i k) (dualCharacter i j) = if j = k then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

def chartCoordinates (i : MaximalChart) (m : Character) : Fin 3 → ℤ :=
  fun j => rayPairing (chartFacet i j) m

def fromChartCoordinates (i : MaximalChart) (v : Fin 3 → ℤ) : Character :=
  ∑ j, v j • dualCharacter i j

@[simp] theorem chartCoordinates_from (i : MaximalChart) (v : Fin 3 → ℤ) :
    chartCoordinates i (fromChartCoordinates i v) = v := by
  funext k
  simp [chartCoordinates, fromChartCoordinates, map_sum, map_zsmul,
    dualCharacter_pairing, mul_ite]

@[simp] theorem fromChartCoordinates_chart (i : MaximalChart) (m : Character) :
    fromChartCoordinates i (chartCoordinates i m) = m := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [fromChartCoordinates, Fin.sum_univ_three, chartCoordinates, rayPairing, dualCharacter,
      chartFacet, chartTriple, maximalConeIndices, ray, v0, v1, v2, v3, v4, v5,
      cross, ConeGenerators.determinant, Pi.add_apply, Pi.smul_apply] <;> ring

/-- Integral characters nonnegative on the indicated rays. -/
def characterMonoid (s : Finset (Fin 6)) : AddSubmonoid Character where
  carrier := {m | ∀ i ∈ s, 0 ≤ rayPairing i m}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    intro i hi
    rw [map_add]
    exact add_nonneg (ha i hi) (hb i hi)

theorem characterMonoid_anti : Antitone characterMonoid := by
  intro s t h m hm i hi
  exact hm i (h hi)

/-- Restriction along a face inclusion is the inclusion on characters. -/
def restrictCharacter {s t : Finset (Fin 6)} (h : t ⊆ s) :
    characterMonoid s →+ characterMonoid t :=
  AddSubmonoid.inclusion (characterMonoid_anti h)

def chartNatCoordinates (i : MaximalChart) :
    characterMonoid (chartFacets i) ≃+ (Fin 3 → ℕ) where
  toFun m j := (chartCoordinates i m j).toNat
  invFun v := ⟨fromChartCoordinates i (fun j => (v j : ℤ)), by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    change 0 ≤ chartCoordinates i (fromChartCoordinates i (fun j => (v j : ℤ))) j
    simp⟩
  left_inv m := by
    apply Subtype.ext
    change fromChartCoordinates i (fun j => ((chartCoordinates i m j).toNat : ℤ)) = m
    have h : (fun j => ((chartCoordinates i m j).toNat : ℤ)) = chartCoordinates i m := by
      funext j
      exact Int.toNat_of_nonneg (m.property _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    rw [h, fromChartCoordinates_chart]
  right_inv v := by
    funext j
    change (chartCoordinates i (fromChartCoordinates i (fun k => (v k : ℤ))) j).toNat = v j
    simp
  map_add' a b := by
    funext j
    have hj : chartFacet i j ∈ chartFacets i := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    change (rayPairing (chartFacet i j) ((a : Character) + b)).toNat =
      (rayPairing (chartFacet i j) a).toNat + (rayPairing (chartFacet i j) b).toNat
    rw [map_add, Int.toNat_add (a.property _ hj) (b.property _ hj)]

/-- The character that has weight zero on the face and weight one on the other chart rays. -/
def faceDenominator (i : MaximalChart) (t : Finset (Fin 6)) : Character :=
  fromChartCoordinates i (fun j => if chartFacet i j ∈ t then 0 else 1)

theorem faceDenominator_pairing {i : MaximalChart} {t : Finset (Fin 6)}
    {a : Fin 6} (ha : a ∈ chartFacets i) :
    rayPairing a (faceDenominator i t) = if a ∈ t then 0 else 1 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
  change chartCoordinates i (fromChartCoordinates i (fun k => if chartFacet i k ∈ t then 0 else 1)) j =
    if chartFacet i j ∈ t then 0 else 1
  rw [chartCoordinates_from]

theorem faceDenominator_mem {i : MaximalChart} {s : Finset (Fin 6)}
    (hs : s ⊆ chartFacets i) (t : Finset (Fin 6)) :
    faceDenominator i t ∈ characterMonoid s := by
  intro a ha
  rw [faceDenominator_pairing (hs ha)]
  split <;> decide

theorem neg_faceDenominator_mem {i : MaximalChart} {t : Finset (Fin 6)}
    (ht : t ⊆ chartFacets i) : -faceDenominator i t ∈ characterMonoid t := by
  intro a ha
  simp [map_neg, faceDenominator_pairing (ht ha), ha]

/-- Every character of a face has a representative in the larger monoid after adding
a sufficiently large multiple of the denominator. -/
theorem exists_add_faceDenominator_mem {i : MaximalChart} {s t : Finset (Fin 6)}
    (hs : s ⊆ chartFacets i) {m : Character} (hm : m ∈ characterMonoid t) :
    ∃ n : ℕ, m + n • faceDenominator i t ∈ characterMonoid s := by
  let bound := fun a => (-(rayPairing a m)).toNat
  let n := s.sup bound
  refine ⟨n, ?_⟩
  intro a ha
  rw [map_add, map_nsmul, faceDenominator_pairing (hs ha), nsmul_eq_mul]
  by_cases hat : a ∈ t
  · simp [hat, hm a hat]
  · have hn : bound a ≤ n := Finset.le_sup (f := bound) ha
    simp [hat]
    dsimp only [bound] at hn
    omega

end Uniruledness.AppendixA
