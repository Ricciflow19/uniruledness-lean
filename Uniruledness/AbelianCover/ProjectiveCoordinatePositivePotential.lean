import Uniruledness.AbelianCover.ProjectiveAffinePotential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The positive projective potential in finite affine coordinates
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators ContDiff InnerProductSpace Topology

noncomputable section

variable {I : Type*} [Fintype I]
private abbrev V := I → ℂ
private abbrev E := EuclideanSpace ℂ I

/-- The squared norm of a projective homogeneous vector. -/
def projectiveHomogeneousNormSq (x : V (I := I)) : ℝ := ∑ j, Complex.normSq (x j)

/-- The squared homogeneous norm in a chart with pivot coordinate one. -/
def projectiveCoordinateNorm (x : V (I := I)) : ℝ := 1 + projectiveHomogeneousNormSq x

/-- The affine projective potential in the ordinary finite complex coordinates. -/
def projectiveCoordinatePotential (x : V (I := I)) : ℝ := Real.log (projectiveCoordinateNorm x)

private def coordinateEquiv : V (I := I) ≃L[ℂ] E (I := I) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)).symm

private theorem coordinateNorm_eq_affineNorm (x : V (I := I)) :
    projectiveCoordinateNorm x = projectiveAffineNorm (coordinateEquiv x) := by
  unfold projectiveCoordinateNorm projectiveHomogeneousNormSq projectiveAffineNorm
  rw [EuclideanSpace.norm_sq_eq]
  simp [coordinateEquiv, Complex.sq_norm]

theorem projectiveCoordinateNorm_pos (x : V (I := I)) : 0 < projectiveCoordinateNorm x := by
  rw [coordinateNorm_eq_affineNorm]
  exact projectiveAffineNorm_pos _

theorem projectiveCoordinateNorm_smooth : ContDiff ℝ ∞ (projectiveCoordinateNorm : V (I := I) → ℝ) := by
  have hFun : (projectiveCoordinateNorm : V (I := I) → ℝ) = projectiveAffineNorm ∘ coordinateEquiv :=
    funext coordinateNorm_eq_affineNorm
  rw [hFun]
  have hE : ContDiff ℝ ∞ (coordinateEquiv : V (I := I) → E (I := I)) := by
    change ContDiff ℝ ∞ ((coordinateEquiv (I := I)).toContinuousLinearMap.restrictScalars ℝ)
    exact ContinuousLinearMap.contDiff _
  exact projectiveAffineNorm_smooth.comp hE

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The standard projective curvature in any finite chart is strictly
positive on each nonzero complex tangent line. -/
theorem projectiveCoordinatePotential_complexLine_pos (x u : V (I := I)) (hu : u ≠ 0) :
    0 < extDeriv (complexPotentialOneForm projectiveCoordinatePotential) x ![u,Complex.I • u] := by
  let e := coordinateEquiv (I := I)
  have hFun : (projectiveCoordinatePotential : V (I := I) → ℝ) = projectiveAffinePotential ∘ e := by
    funext y
    exact congrArg Real.log (coordinateNorm_eq_affineNorm y)
  rw [hFun]
  have hSmooth : ContDiffAt ℝ 2 (projectiveAffinePotential : E (I := I) → ℝ) (e x) :=
    projectiveAffinePotential_smooth.contDiffAt.of_le (by simp)
  have hCurv := extDeriv_complexPotentialOneForm_comp_of_holomorphic hSmooth
    (e.toContinuousLinearMap.analyticAt x)
  have hDerivative : fderiv ℝ (e : V (I := I) → E (I := I)) x = e.toContinuousLinearMap.restrictScalars ℝ := by
    exact (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.fderiv
  rw [hCurv, hDerivative]
  have hV : (fun j : Fin 2 => e (![u,Complex.I • u] j)) = ![e u,Complex.I • e u] := by
    funext j
    fin_cases j <;> simp
  change 0 < extDeriv (complexPotentialOneForm projectiveAffinePotential) (e x)
    (fun j : Fin 2 => e (![u,Complex.I • u] j))
  rw [hV]
  exact projectiveAffinePotential_complexLine_pos (e x) (e u)
    (fun h => hu (e.injective (h.trans e.map_zero.symm)))

end

end Uniruledness.AbelianCover
