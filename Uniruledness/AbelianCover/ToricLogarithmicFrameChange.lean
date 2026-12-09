import Mathlib.LinearAlgebra.Determinant
import Uniruledness.AbelianCover.ToricStandardLogResidues

/-!
# Changing between the fixed logarithmic frame and a chart ray frame
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

private def chartRayMatrix (i : MaximalChart) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun j => ![(ray (chartFacet i j)).x, (ray (chartFacet i j)).y, (ray (chartFacet i j)).z]

set_option maxRecDepth 4000 in
private theorem chartRayMatrix_det_isUnit (i : MaximalChart) :
    IsUnit (chartRayMatrix i).det := by
  rw [Matrix.det_fin_three]
  fin_cases i <;> decide

/-- Read a standard logarithmic vector by the rays of a maximal chart. -/
noncomputable def toricStandardToChartLog (i : MaximalChart) (s : Finset (Fin 6)) :
    (Fin 3 → ChartRing R s) →ₗ[ChartRing R s] (Fin 3 → ChartRing R s) :=
  LinearMap.pi (fun j => toricStandardRayFunctional R s (chartFacet i j))

set_option backward.isDefEq.respectTransparency false in
private theorem toricStandardToChartLog_matrix (i : MaximalChart) (s : Finset (Fin 6)) :
    let A := ChartRing R s
    let b := Pi.basisFun A (Fin 3)
    LinearMap.toMatrix b b (toricStandardToChartLog R i s) =
      (Int.castRingHom A).mapMatrix (chartRayMatrix i) := by
  let A := ChartRing R s
  apply Matrix.ext
  intro j k
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change toricStandardRayFunctional R s (chartFacet i j) (Pi.basisFun A (Fin 3) k) = _
  rw [Pi.basisFun_apply]
  fin_cases k <;> simp [toricStandardRayFunctional, chartRayMatrix, smul_eq_mul, Pi.single_apply]

/-- The unimodular chart rays give a change of logarithmic coordinates
over every affine face ring. -/
noncomputable def toricStandardToChartLogEquiv (i : MaximalChart) (s : Finset (Fin 6)) :
    (Fin 3 → ChartRing R s) ≃ₗ[ChartRing R s] (Fin 3 → ChartRing R s) := by
  let A := ChartRing R s
  let f := toricStandardToChartLog R i s
  let b := Pi.basisFun A (Fin 3)
  have hMat : LinearMap.toMatrix b b f = (Int.castRingHom A).mapMatrix (chartRayMatrix i) :=
    toricStandardToChartLog_matrix R i s
  have hDet : IsUnit (LinearMap.toMatrix b b f).det := by
    rw [hMat, ← RingHom.map_det]
    exact (chartRayMatrix_det_isUnit i).map (Int.castRingHom A)
  exact LinearEquiv.ofIsUnitDet hDet

theorem toricStandardToChartLogEquiv_cotangent {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (η : Ω[ChartRing R s⁄R]) :
    toricStandardToChartLogEquiv R i s (toricStandardLogCotangent R s η) =
      fun j => toricRayCotangent R s (chartFacet i j) η := by
  funext j
  change toricStandardRayFunctional R s (chartFacet i j) (toricStandardLogCotangent R s η) = _
  exact DFunLike.congr_fun (toricStandardRayFunctional_cotangent R h (chartFacet i j)) η

end Uniruledness.AbelianCover
