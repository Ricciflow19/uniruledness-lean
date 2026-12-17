import Uniruledness.AbelianCover.BranchScrollAffineSecantDomain
import Uniruledness.AbelianCover.GenericDiagonalCubicSplitting
import Uniruledness.AbelianCover.NormalizationDiagonalCubicPoints

/-!
# A secant point of the normalization over the generic scroll parameter
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance genericSecantPointIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev F := RatFunc K
private abbrev L := KummerField (branchScrollGenericCubicRatios K)
private abbrev t := algebraMap (F K) (L K) (branchScrollGenericParameter K)

private theorem genericDiagonalCoefficients_map (i : Fin 4) :
    algebraMap (F K) (L K) (branchScrollGenericDiagonalCoefficients K i) =
      branchScrollDiagonalCoefficients (branchScrollForward (t K)) i := by
  have h₂ : algebraMap (F K) (L K) 2 = 2 := map_natCast _ 2
  have h₃ : algebraMap (F K) (L K) 3 = 3 := map_natCast _ 3
  fin_cases i <;> simp [branchScrollGenericDiagonalCoefficients, branchScrollDiagonalCoefficients,
    branchScrollMinor, branchScrollForward, t, h₂, h₃]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The point obtained by the secant formulas at the generic scroll
parameter lies in the actual first normalization chart after the
specified finite field extension. -/
theorem hBranchNormalization_genericSecantPoint
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    letI : Algebra K (L K) := ((algebraMap (F K) (L K)).comp (algebraMap K (F K))).toAlgebra
    ∃ q : Fin 3 → L K, q 1 = t K ∧ hBranchChartValue 0 3 q ≠ 0 ∧
      ∃ y : Spec (CommRingCat.of (L K)) ⟶ toricKummerCover K (hBranchRatio K),
        y ≫ toricKummerCoverMap K (hBranchRatio K) =
          Spec.map (CommRingCat.ofHom ((MvPolynomial.aeval q).toRingHom.comp
            (maximalChartRingEquiv K 0).toRingHom)) ≫ maximalChartInclusion K 0 := by
  letI : Algebra K (L K) := ((algebraMap (F K) (L K)).comp (algebraMap K (F K))).toAlgebra
  letI : CharZero (L K) := inferInstance
  let ω : L K := algebraMap (F K) (L K) (algebraMap K (F K) ξ)
  have hω : IsPrimitiveRoot ω 3 :=
    (hξ.map_of_injective (algebraMap K (F K)).injective).map_of_injective (algebraMap (F K) (L K)).injective
  have ht : t K ≠ 0 := by
    change algebraMap (F K) (L K) (algebraMap (Polynomial K) (F K) Polynomial.X) ≠ 0
    exact (map_ne_zero_iff _ (algebraMap (F K) (L K)).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (F K))).mpr Polynomial.X_ne_zero)
  have hD : branchScrollMinor (branchScrollForward (t K)) 0 1 2 ≠ 0 := by
    change branchScrollDiagonalCoefficients (branchScrollForward (t K)) 3 ≠ 0
    rw [← genericDiagonalCoefficients_map K 3]
    exact (map_ne_zero_iff _ (algebraMap (F K) (L K)).injective).mpr
      (branchScrollGenericDiagonalCoefficients_ne_zero K 3)
  obtain ⟨r, hr, hSplit⟩ := branchScrollGenericCubicSplits K hξ
  obtain ⟨a, _, h₃, hx⟩ := branchScrollAffineSecant_admissible hω (t K) ht r hr hD
  let w := branchScrollAffineSecant r ω a 0
  have hFermat : fermatCubic (fermatAffineSecant ω a 0) = 0 :=
    cubicSecantThird_on_cubic _ _ (fermatFirstLine_on_cubic _ _)
      (fermatSecondLine_on_cubic hω.pow_eq_one _ _)
  have hScale : (fun i => r i * w i) = fermatAffineSecant ω a 0 := by
    funext i
    change r i * (fermatAffineSecant ω a 0 i / r i) = _
    rw [mul_comm, div_mul_cancel₀ _ (hr i)]
  have hCubic := (hSplit w).mp (hScale.symm ▸ hFermat)
  have hw : ∑ i, branchScrollDiagonalCoefficients (branchScrollForward (t K)) i * w i ^ 3 = 0 := by
    simpa only [genericDiagonalCoefficients_map K] using hCubic
  exact hBranchNormalization_point_of_diagonalCubic K (L K) hζ (t K) w hD hw hx h₃

end

end Uniruledness.AbelianCover
