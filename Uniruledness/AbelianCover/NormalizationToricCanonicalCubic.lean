import Uniruledness.AbelianCover.NormalizationAdaptedTrilinearCurvaturePairing
import Uniruledness.AbelianCover.NormalizationToricTripleRelations
import Uniruledness.AppendixA.RealToricCubicRelations

/-!
# The analytic canonical cubic on the toric subspace of the cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance canonicalCubicBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance canonicalCubicBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev M := normalizationComplexPoints
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)
private abbrev Coh (R : NormalizationExceptionalDivisorAtlas) := AtlasDeRhamTwo (c R) (A R)

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private theorem adaptedToricDivisorCurvatureClass_eq_of_coordinates (d e : InvariantDivisor)
    (h : classCoordinates e = classCoordinates d) :
    R.adaptedToricDivisorCurvatureClass e = R.adaptedToricDivisorCurvatureClass d := by
  rw [R.adaptedToricDivisorCurvatureClass_eq_ordinary, R.adaptedToricDivisorCurvatureClass_eq_ordinary]
  unfold normalizationToricDivisorCurvatureClassOrdinary
  rw [normalizationToricDivisorCurvatureClass_eq_of_coordinates _ _ h]

private abbrev P := R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2)
private abbrev H := R.adaptedToricDivisorCurvatureClass (boundaryDivisor 5)
private abbrev Q := R.adaptedToricDivisorCurvatureClass (liftCoordinates ⟨0, 1, 0⟩)

private theorem basisP_eq : liftCoordinates ⟨1, 0, 0⟩ = boundaryDivisor 2 := by
  funext i
  fin_cases i <;> rfl

private theorem basisQ_eq : liftCoordinates ⟨0, 1, 0⟩ = boundaryDivisor 1 + boundaryDivisor 5 := by
  funext i
  fin_cases i <;> rfl

private theorem basisH_eq : liftCoordinates ⟨0, 0, 1⟩ = boundaryDivisor 5 := by
  funext i
  fin_cases i <;> rfl

private theorem basisQ_decomposition : Q R = R.adaptedToricDivisorCurvatureClass (boundaryDivisor 1) + H R := by
  unfold Q
  rw [basisQ_eq]
  exact R.adaptedToricDivisorAddHom.map_add _ _

private theorem rayZero_coordinates :
    R.adaptedToricDivisorCurvatureClass (boundaryDivisor 0) = (-2 : ℝ) • P R + Q R := by
  let D := (-2 : ℤ) • boundaryDivisor 2 + liftCoordinates ⟨0, 1, 0⟩
  have h : classCoordinates (boundaryDivisor 0) = classCoordinates D := by decide
  have hD := R.adaptedToricDivisorCurvatureClass_eq_of_coordinates D (boundaryDivisor 0) h
  refine hD.trans ?_
  change R.adaptedToricDivisorAddHom D = _
  rw [show D = (-2 : ℤ) • boundaryDivisor 2 + liftCoordinates ⟨0, 1, 0⟩ from rfl, map_add, map_zsmul]
  change (-2 : ℤ) • P R + Q R = _
  norm_num [← Int.cast_smul_eq_zsmul ℝ]

private theorem rayOne_coordinates :
    R.adaptedToricDivisorCurvatureClass (boundaryDivisor 1) = Q R - H R := by
  rw [R.basisQ_decomposition, add_sub_cancel_right]

private theorem rayThree_or_four_coordinates (i : Fin 6) (hi : i = 3 ∨ i = 4) :
    R.adaptedToricDivisorCurvatureClass (boundaryDivisor i) = P R - Q R + H R := by
  let D := boundaryDivisor 2 - liftCoordinates ⟨0, 1, 0⟩ + boundaryDivisor 5
  have h : classCoordinates (boundaryDivisor i) = classCoordinates D := by
    rcases hi with rfl | rfl <;> decide
  refine (R.adaptedToricDivisorCurvatureClass_eq_of_coordinates D (boundaryDivisor i) h).trans ?_
  change R.adaptedToricDivisorAddHom D = _
  exact (R.adaptedToricDivisorAddHom.map_add _ _).trans (by rw [map_sub]; rfl)

private theorem canonicalCube_coordinates :
    normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass =
      (-3 : ℝ) • P R + (2 : ℝ) • H R := by
  rw [normalizationCanonicalCubeCurvatureClass_ordinary_coordinates, map_add, map_zsmul, map_zsmul,
    basisP_eq, basisH_eq, ← R.adaptedToricDivisorCurvatureClass_eq_ordinary,
    ← R.adaptedToricDivisorCurvatureClass_eq_ordinary]
  change (-3 : ℤ) • P R + (2 : ℤ) • H R = _
  norm_num [← Int.cast_smul_eq_zsmul ℝ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized canonical cube pairing on the toric pullback subspace
has exactly the coefficients of the cubic intersection formula. -/
theorem adaptedCanonicalCubePairing_toric_coordinates (k : Fin 3)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source,
        toricKummerCoverMap ℂ (hBranchRatio ℂ) (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
          Nonempty (NormalizationRayZeroFrameData R i)) (x y z : ℝ) :
    let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
    let β := x • P R + y • Q R + z • H R
    R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k toricProjectiveRealBasis) C β β /
      (27 * (-4 * Real.pi) ^ 3) = 2 * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z) := by
  let b := rayZeroNormalRealBasis k toricProjectiveRealBasis
  let κ : ℝ := 27 * (-4 * Real.pi) ^ 3
  let T := κ⁻¹ • R.adaptedTrilinearCurvaturePairing b
  let D := fun a => R.adaptedToricDivisorCurvatureClass (boundaryDivisor a)
  have hApply (C E F : Coh R) : T C E F = R.adaptedMixedCurvaturePairing b C E F / κ := by
    simp only [T, LinearMap.smul_apply, smul_eq_mul, R.adaptedTrilinearCurvaturePairing_apply, div_eq_mul_inv, mul_comm]
  have hFirst (C E F : Coh R) : T C E F = T E C F := by
    rw [hApply, hApply, R.adaptedMixedCurvaturePairing_swap_first]
  have hLast (C E F : Coh R) : T C E F = T C F E := by
    rw [hApply, hApply, R.adaptedMixedCurvaturePairing_swap_last]
  have hNo (r : Fin 3 → Fin 6) (h : ¬ ∃ i : MaximalChart, ∀ j, r j ∈ chartFacets i) :
      T (D (r 0)) (D (r 1)) (D (r 2)) = 0 := by
    rw [hApply, R.adaptedMixedCurvaturePairing_toric_nonface b r h, zero_div]
  have h05P : T (D 0) (D 5) (D 2) = 0 := hNo ![0, 5, 2] (by decide)
  have h05H : T (D 0) (D 5) (D 5) = 0 := hNo ![0, 5, 5] (by decide)
  have h05Q : T (D 0) (D 5) (Q R) = 0 := by
    rw [R.basisQ_decomposition, map_add, h05H]
    exact (add_zero _).trans (hNo ![0, 5, 1] (by decide))
  have h12P : T (D 1) (D 2) (D 2) = 0 := hNo ![1, 2, 2] (by decide)
  have h12H : T (D 1) (D 2) (D 5) = 0 := hNo ![1, 2, 5] (by decide)
  have h12Q : T (D 1) (D 2) (Q R) = 0 := by
    rw [R.basisQ_decomposition, map_add, h12H]
    exact (add_zero _).trans (hNo ![1, 2, 1] (by decide))
  have h234 : T (D 2) (D 3) (D 4) = 0 := hNo ![2, 3, 4] (by decide)
  have h345 : T (D 3) (D 4) (D 5) = 0 := hNo ![3, 4, 5] (by decide)
  have hNorm : T (D 0) (D 2) (D 2) = 1 := by
    rw [hApply, R.adaptedMixedCurvaturePairing_toric_rayZero_P_square k hAdapted]
    exact div_self (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
  have h0 : D 0 = (-2 : ℝ) • P R + Q R := R.rayZero_coordinates
  have h1 : D 1 = Q R - H R := R.rayOne_coordinates
  have h3 : D 3 = P R - Q R + H R := R.rayThree_or_four_coordinates _ (Or.inl rfl)
  have h4 : D 4 = P R - Q R + H R := R.rayThree_or_four_coordinates _ (Or.inr rfl)
  rw [h0] at h05P h05Q h05H hNorm
  rw [h1] at h12P h12Q h12H
  rw [h3, h4] at h234 h345
  dsimp only
  rw [R.canonicalCube_coordinates, ← hApply]
  exact toricCanonicalCube_square_of_real_trilinear T (P R) (Q R) (H R) hFirst hLast
    h05P h05Q h05H h12P h12Q h12H h234 h345 hNorm x y z

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
