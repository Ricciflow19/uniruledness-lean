import Uniruledness.AbelianCover.TopExteriorPowerBasis
import Uniruledness.AbelianCover.ToricCanonicalFractionFrames
import Uniruledness.AbelianCover.ToricRationalLogCotangent

/-!
# The common logarithmic volume form of the toric base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Module Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance rationalVolumeIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev A (i : MaximalChart) := ChartRing K (chartFacets i)

local instance rationalVolumeGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra
local instance rationalVolumeDomain (i : MaximalChart) : IsDomain (A K i) := chartRing_isDomain K _

/-- Extend the actual regular basis of a maximal chart to the common
rational cotangent space. -/
def toricRationalRegularBasis (i : MaximalChart) : Basis (Fin 3) (F K) Ω[F K⁄K] := by
  letI := branchLogFaceAlgebra K (maximalFace i)
  letI := branchLogFaceScalarTower K (maximalFace i)
  letI := branchLogFaceIsFractionRing K (maximalFace i)
  exact fractionCotangentBasis K (A K i) (F K) (maximalChartCotangentBasis K i)

private abbrev d (i : MaximalChart) : A K i :=
  (LinearMap.toMatrix (maximalChartCotangentBasis K i) (Pi.basisFun (A K i) (Fin 3))
    (toricStandardLogCotangent K (chartFacets i))).det

private abbrev W := ⋀[F K]^3 Ω[F K⁄K]
private abbrev w (i : MaximalChart) : W K := exteriorPower.ιMulti (F K) 3 (toricRationalRegularBasis K i)

private def rationalVolumeCoordinate : W K →ₗ[F K] F K :=
  (topExteriorPowerEquiv (Pi.basisFun (F K) (Fin 3))).symm.toLinearMap.comp
    (exteriorPower.map 3 (toricRationalLogCotangent K))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rationalVolumeCoordinate_w (i : MaximalChart) :
    rationalVolumeCoordinate K (w K i) = branchLogFaceFieldMap K (maximalFace i) (d K i) := by
  let s := maximalFace i
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  let b := maximalChartCotangentBasis K i
  let B := toricRationalRegularBasis K i
  let p := toricRationalLogCotangent K
  let c := Pi.basisFun (F K) (Fin 3)
  let E := topExteriorPowerEquiv c
  have hMatrix : LinearMap.toMatrix B c p =
      (branchLogFaceFieldMap K s).mapMatrix
        (LinearMap.toMatrix b (Pi.basisFun (A K i) (Fin 3)) (toricStandardLogCotangent K s.val)) := by
    ext j k
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, RingHom.mapMatrix_apply, Matrix.map_apply,
      LinearMap.toMatrix_apply, Pi.basisFun_repr]
    have hb : B k = KaehlerDifferential.map K K (A K i) (F K) (b k) :=
      fractionCotangentBasis_apply K (A K i) (F K) b k
    rw [hb]
    exact congrFun (toricRationalLogCotangent_onFace K s (b k)) j
  have hw := topExteriorPower_map_basis B c p
  change E.symm (exteriorPower.map 3 p (w K i)) = _
  rw [hw, map_smul, ← topExteriorPowerEquiv_apply_one c, E.symm_apply_apply,
    smul_eq_mul, mul_one, hMatrix, ← RingHom.map_det]

set_option backward.isDefEq.respectTransparency false in
private theorem rationalVolumeCoordinate_factor (i : MaximalChart) :
    ∃ u : (A K i)ˣ, rationalVolumeCoordinate K (w K i) =
      branchLogFaceFieldMap K (maximalFace i) u * toricCanonicalChartFunction K i := by
  have h : Associated (toricCanonicalChartMonomial K i) (d K i) := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    rw [toricCanonicalChartMonomial_eq_product]
    exact (toricStandardLogCotangent_determinantIdeal K i).symm
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  rw [rationalVolumeCoordinate_w, ← hu, map_mul, mul_comm]
  rfl

theorem toricCanonicalChartFunction_ne_zero (i : MaximalChart) :
    toricCanonicalChartFunction K i ≠ 0 := by
  letI := branchLogFaceAlgebra K (maximalFace i)
  letI := branchLogFaceIsFractionRing K (maximalFace i)
  have h (j : Fin 3) : chartCoordinateMonomial K i j ≠ 0 := by
    intro hc
    have hX := congrArg (maximalChartRingEquiv K i) hc
    rw [maximalChartRingEquiv_coordinateMonomial, map_zero] at hX
    exact MvPolynomial.X_ne_zero j hX
  change algebraMap (A K i) (F K) (toricCanonicalChartMonomial K i) ≠ 0
  rw [toricCanonicalChartMonomial_eq_product, map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ hj
  exact h j ((IsFractionRing.injective (A K i) (F K)) (hj.trans (map_zero _).symm))

private theorem rationalVolumeCoordinate_w_ne_zero (i : MaximalChart) :
    rationalVolumeCoordinate K (w K i) ≠ 0 := by
  obtain ⟨u, hu⟩ := rationalVolumeCoordinate_factor K i
  rw [hu]
  exact mul_ne_zero ((u.isUnit.map (branchLogFaceFieldMap K (maximalFace i))).ne_zero)
    (toricCanonicalChartFunction_ne_zero K i)

private theorem rationalVolumeCoordinate_injective : Function.Injective (rationalVolumeCoordinate K) := by
  let E := topExteriorPowerEquiv (toricRationalRegularBasis K 0)
  intro x y h
  obtain ⟨a, rfl⟩ := E.surjective x
  obtain ⟨b, rfl⟩ := E.surjective y
  have hE (t : F K) : E t = t • w K 0 := rfl
  rw [hE, hE, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact congrArg E (mul_right_cancel₀ (rationalVolumeCoordinate_w_ne_zero K 0) h)

/-- The rational torus volume form whose logarithmic determinant is one. -/
def toricRationalLogarithmicVolume : W K :=
  (rationalVolumeCoordinate K (w K 0))⁻¹ • w K 0

private theorem rationalVolumeCoordinate_logarithmicVolume :
    rationalVolumeCoordinate K (toricRationalLogarithmicVolume K) = 1 := by
  rw [toricRationalLogarithmicVolume, map_smul, smul_eq_mul,
    inv_mul_cancel₀ (rationalVolumeCoordinate_w_ne_zero K 0)]

theorem toricRationalLogarithmicVolume_ne_zero : toricRationalLogarithmicVolume K ≠ 0 := by
  intro h
  have h' := rationalVolumeCoordinate_logarithmicVolume K
  rw [h, map_zero] at h'
  exact zero_ne_one h'

/-- In a single common rational volume frame, the regular canonical
form on each chart is its invariant canonical monomial times a chart unit. -/
theorem toricRationalRegularVolume_eq (i : MaximalChart) :
    ∃ u : (A K i)ˣ, w K i =
      (branchLogFaceFieldMap K (maximalFace i) u * toricCanonicalChartFunction K i) •
        toricRationalLogarithmicVolume K := by
  obtain ⟨u, hu⟩ := rationalVolumeCoordinate_factor K i
  refine ⟨u, rationalVolumeCoordinate_injective K ?_⟩
  rw [hu, map_smul, rationalVolumeCoordinate_logarithmicVolume, smul_eq_mul, mul_one]

end

end Uniruledness.AbelianCover
