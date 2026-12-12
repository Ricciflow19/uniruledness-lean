import Mathlib.FieldTheory.RatFunc.Basic
import Uniruledness.AbelianCover.BranchScrollDiagonalCubic
import Uniruledness.AbelianCover.GenericBranchScrollFiberCoordinates
import Uniruledness.AbelianCover.KummerField

/-!
# The diagonal cubic at the generic parameter becomes a Fermat cubic over a finite extension
-/

namespace Uniruledness.AbelianCover

open Polynomial
open scoped BigOperators

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

/-- The parameter of the scroll over the rational function field. -/
def branchScrollGenericParameter : RatFunc K := algebraMap K[X] (RatFunc K) X

/-- The four diagonal coefficients at the generic parameter. -/
def branchScrollGenericDiagonalCoefficients : Fin 4 → RatFunc K :=
  branchScrollDiagonalCoefficients (branchScrollForward (branchScrollGenericParameter K))

theorem branchScrollGenericDiagonalCoefficients_map_over (E : Type*) [Field E] [Algebra (RatFunc K) E]
    (i : Fin 4) :
    algebraMap (RatFunc K) E (branchScrollGenericDiagonalCoefficients K i) =
      branchScrollDiagonalCoefficients (branchScrollForward (branchScrollParameterOver K E)) i := by
  have h₂ : algebraMap (RatFunc K) E 2 = 2 := map_natCast _ 2
  have h₃ : algebraMap (RatFunc K) E 3 = 3 := map_natCast _ 3
  fin_cases i <;> simp [branchScrollGenericDiagonalCoefficients, branchScrollDiagonalCoefficients,
    branchScrollMinor, branchScrollForward, branchScrollGenericParameter, branchScrollParameterOver, h₂, h₃]

set_option backward.isDefEq.respectTransparency false in
private theorem genericParameter_cubic_ne_zero (a b : ℤ) (hb : b ≠ 0) :
    let t := branchScrollGenericParameter K
    t ^ 3 + a * t ^ 2 + b ≠ 0 := by
  let P : K[X] := X ^ 3 + C (a : K) * X ^ 2 + C (b : K)
  have hP : P ≠ 0 := by
    intro h
    have h₀ := congrArg (Polynomial.eval (0 : K)) h
    exact hb (by simpa [P] using h₀)
  have h : algebraMap K[X] (RatFunc K) P ≠ 0 :=
    (map_ne_zero_iff (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective K[X] (RatFunc K))).mpr hP
  simpa [P, branchScrollGenericParameter] using h

/-- None of the signed minors vanishes at the generic point of the base line. -/
theorem branchScrollGenericDiagonalCoefficients_ne_zero (i : Fin 4) :
    branchScrollGenericDiagonalCoefficients K i ≠ 0 := by
  let t := branchScrollGenericParameter K
  obtain ⟨h₀, h₁, h₂, h₃⟩ := branchScrollForward_minors t
  fin_cases i
  · change -branchScrollMinor (branchScrollForward t) 1 2 3 ≠ 0
    rw [h₃, neg_neg]
    simpa only [Int.cast_ofNat, Int.cast_one] using genericParameter_cubic_ne_zero K 3 1 (by decide)
  · change branchScrollMinor (branchScrollForward t) 0 2 3 ≠ 0
    rw [h₂]
    apply neg_ne_zero.mpr
    simpa [sub_eq_add_neg] using genericParameter_cubic_ne_zero K 1 (-1) (by decide)
  · change -branchScrollMinor (branchScrollForward t) 0 1 3 ≠ 0
    rw [h₁]
    apply neg_ne_zero.mpr
    simpa only [Int.cast_ofNat] using genericParameter_cubic_ne_zero K 3 3 (by decide)
  · change branchScrollMinor (branchScrollForward t) 0 1 2 ≠ 0
    rw [h₀]
    simpa using genericParameter_cubic_ne_zero K 1 1 (by decide)

/-- The three relative diagonal coefficients determine the finite splitting field for the generic fiber. -/
def branchScrollGenericCubicRatios (i : Fin 3) : RatFunc K :=
  branchScrollGenericDiagonalCoefficients K i.castSucc / branchScrollGenericDiagonalCoefficients K 3

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Three radicals in the finite splitting field rescale the coefficients
of the generic diagonal cubic. The last rescaling constant is one. -/
theorem branchScrollGenericCubicCoefficientRoots {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    let F := RatFunc K
    let L := KummerField (branchScrollGenericCubicRatios K)
    let c := branchScrollGenericDiagonalCoefficients K
    ∃ r : Fin 4 → L, (∀ i, r i ≠ 0) ∧ r 3 = 1 ∧
      ∀ i, r i ^ 3 * algebraMap F L (c 3) = algebraMap F L (c i) := by
  let F := RatFunc K
  let L := KummerField (branchScrollGenericCubicRatios K)
  let c := branchScrollGenericDiagonalCoefficients K
  have hc₃ : c 3 ≠ 0 := branchScrollGenericDiagonalCoefficients_ne_zero K 3
  have hξF := hξ.map_of_injective (algebraMap K F).injective
  have hq (i : Fin 3) : branchScrollGenericCubicRatios K i ≠ 0 :=
    div_ne_zero (branchScrollGenericDiagonalCoefficients_ne_zero K i.castSucc) hc₃
  obtain ⟨v, hv, _⟩ := exists_kummerField_radicals (branchScrollGenericCubicRatios K) hξF hq
  let r : Fin 4 → L := Fin.lastCases 1 v
  have hScale (i : Fin 4) : r i ^ 3 * algebraMap F L (c 3) = algebraMap F L (c i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [r, Fin.lastCases_last, one_pow, one_mul] <;> rfl
    · simp only [r, Fin.lastCases_castSucc]
      rw [hv, ← map_mul]
      exact congrArg (algebraMap F L) (div_mul_cancel₀ (c j.castSucc) hc₃)
  have hNonzero (i : Fin 4) : r i ≠ 0 := by
    intro h
    have he := hScale i
    rw [h, zero_pow (by decide : 3 ≠ 0), zero_mul] at he
    exact branchScrollGenericDiagonalCoefficients_ne_zero K i ((algebraMap F L).injective (he.symm.trans (map_zero _).symm))
  exact ⟨r, hNonzero, Fin.lastCases_last, hScale⟩

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Scaling by three cubic radicals puts the generic diagonal equation
in Fermat form after a finite extension of the rational function field. -/
theorem branchScrollGenericCubicSplits {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    let F := RatFunc K
    let L := KummerField (branchScrollGenericCubicRatios K)
    let c := branchScrollGenericDiagonalCoefficients K
    ∃ r : Fin 4 → L, (∀ i, r i ≠ 0) ∧
      ∀ w : Fin 4 → L, fermatCubic (fun i => r i * w i) = 0 ↔
        ∑ i, algebraMap F L (c i) * w i ^ 3 = 0 := by
  let F := RatFunc K
  let L := KummerField (branchScrollGenericCubicRatios K)
  let c := branchScrollGenericDiagonalCoefficients K
  have hc₃ : c 3 ≠ 0 := branchScrollGenericDiagonalCoefficients_ne_zero K 3
  obtain ⟨r, hNonzero, _, hScale⟩ := branchScrollGenericCubicCoefficientRoots K hξ
  refine ⟨r, hNonzero, fun w => ?_⟩
  have hEq : fermatCubic (fun i => r i * w i) * algebraMap F L (c 3) =
      ∑ i, algebraMap F L (c i) * w i ^ 3 := by
    rw [fermatCubic, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, mul_right_comm, hScale]
  rw [← hEq, mul_eq_zero]
  exact ⟨Or.inl, fun h => h.resolve_right ((map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr hc₃)⟩

end

end Uniruledness.AbelianCover
