import Uniruledness.AbelianCover.NormalizationCanonicalMixedToricExceptional
import Uniruledness.AbelianCover.NormalizationToricCanonicalCubic

/-!
# The canonical pairing in the toric and exceptional coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

local instance canonicalCoordinateBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance canonicalCoordinateBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev G := ULift CoverCharacter
private abbrev V := Fin 3 → ℂ
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)
private abbrev Coh (R : NormalizationExceptionalDivisorAtlas) := AtlasDeRhamTwo (c R) (A R)

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private theorem ambient_transition (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem adaptedMixedCurvaturePairing_square_expansion (b : Module.Basis (Fin 6) ℝ V)
    (C B : Coh R) (u : G → ℝ) :
    let T := R.adaptedMixedCurvaturePairing b C
    let S := B + ∑ a, u a • R.curvatureClass a
    T S S = T B B + 2 * (∑ a, u a * T (R.curvatureClass a) B) +
      ∑ a, u a ^ 2 * T (R.curvatureClass a) (R.curvatureClass a) := by
  refine Quotient.inductionOn C fun c₀ => ?_
  let C' : Coh R := Submodule.Quotient.mk c₀
  let T := R.adaptedMixedCurvaturePairing b C'
  let S := B + ∑ a, u a • R.curvatureClass a
  let Q := atlasDeRhamTwoCurvatureSquarePairing (μ := volume) b (c R) (A R) R.weight R.weight_sum R.weight_support
    (fun i j => (R.weight_smooth i j).of_le (by simp))
    (fun i j x hx => (R.ambient_transition i j x hx).contDiffAt)
    (fun i j x hx => (R.ambient_transition i j x hx).differentiableAt.hasFDerivAt) C'
  have hSelf (a : Coh R) : T a a = Q a := atlasDeRhamTwoMixedCurvaturePairing_self (μ := volume)
    b (c R) (A R) R.weight R.weight_sum R.weight_support (fun i j => (R.weight_smooth i j).of_le (by simp))
    (fun i j x hx => (R.ambient_transition i j x hx).contDiffAt)
    (fun i j x hx => (R.ambient_transition i j x hx).differentiableAt.hasFDerivAt) C' a
  change T S S = T B B + 2 * (∑ a, u a * T (R.curvatureClass a) B) +
    ∑ a, u a ^ 2 * T (R.curvatureClass a) (R.curvatureClass a)
  simp only [hSelf]
  exact R.curvatureSquareExpansion (μ := volume) b c₀ B u

/-- A real class expressed in the three toric pullback classes with
coordinates x, y and z. -/
def adaptedToricBackground (x y z : ℝ) : Coh R :=
  x • R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2) +
    y • R.adaptedToricDivisorCurvatureClass (liftCoordinates ⟨0, 1, 0⟩) +
    z • R.adaptedToricDivisorCurvatureClass (boundaryDivisor 5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The zero-sum exceptional combination cancels the toric-exceptional
cross term and leaves the diagonal sum in the canonical cubic. -/
theorem normalizedCanonicalCubePairing_coordinate_formula (k : Fin 3)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) (x y z : ℝ) (u : G → ℝ) (hSum : ∑ a, u a = 0) :
    let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
    let β := R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a
    R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k toricProjectiveRealBasis) C β β /
      (-4 * Real.pi) ^ 3 = 54 * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z) + ∑ a, 6 * (u a) ^ 2 := by
  let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
  let B := R.adaptedToricBackground x y z
  let b := rayZeroNormalRealBasis k toricProjectiveRealBasis
  let T := R.adaptedMixedCurvaturePairing b C
  let δ : ℝ := (-4 * Real.pi) ^ 3
  let Q := x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z
  have hBase : T B B / δ = 54 * Q := by
    have h := R.adaptedCanonicalCubePairing_toric_coordinates k hAdapted x y z
    change T B B / (27 * δ) = 2 * Q at h
    rw [mul_comm (27 : ℝ), ← div_div, div_eq_iff (by norm_num : (27 : ℝ) ≠ 0)] at h
    rw [h]
    ring
  have hMixed (a : G) : T (R.curvatureClass a) B / δ = -3 * x :=
    R.normalizedCanonicalCubePairing_single_exceptional_toric k hAdapted a x y z
  have hDiag (a : G) : T (R.curvatureClass a) (R.curvatureClass a) / δ = 6 :=
    R.canonicalCubeMixedCurvaturePairing_exceptional_diagonal_normalized k hAdapted a
  have hCross : (∑ a, u a * T (R.curvatureClass a) B) / δ = 0 := by
    rw [Finset.sum_div]
    simp_rw [mul_div_assoc, hMixed]
    rw [← Finset.sum_mul, hSum, zero_mul]
  have hSquares : (∑ a, (u a) ^ 2 * T (R.curvatureClass a) (R.curvatureClass a)) / δ = ∑ a, 6 * (u a) ^ 2 := by
    rw [Finset.sum_div]
    simp_rw [mul_div_assoc, hDiag, mul_comm (_ ^ 2) (6 : ℝ)]
  dsimp only
  rw [R.adaptedMixedCurvaturePairing_square_expansion b C B u, add_div, add_div, mul_div_assoc (2 : ℝ)]
  change T B B / δ + 2 * ((∑ a, u a * T (R.curvatureClass a) B) / δ) +
    ((∑ a, (u a) ^ 2 * T (R.curvatureClass a) (R.curvatureClass a)) / δ) = _
  rw [hBase, hCross, hSquares, mul_zero, add_zero]

/-- The canonical class pairs positively with a square in the Kähler
coordinates of the paper. -/
theorem normalizedCanonicalCubePairing_coordinate_pos (k : Fin 3)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (u : G → ℝ) (hSum : ∑ a, u a = 0) :
    let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
    let β := R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a
    0 < R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k toricProjectiveRealBasis) C β β /
      (-4 * Real.pi) ^ 3 := by
  dsimp only
  rw [R.normalizedCanonicalCubePairing_coordinate_formula k hAdapted x y z u hSum]
  have hSquares : 0 ≤ ∑ a, 6 * (u a) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  exact add_pos_of_pos_of_nonneg (by positivity) hSquares

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
