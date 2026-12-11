import Uniruledness.AbelianCover.ExceptionalWallRealification
import Uniruledness.AbelianCover.NormalizationUnramifiedInverseTangent

/-!
# Continuous real tangent bases along the two affine wall lifts
-/

namespace Uniruledness.AbelianCover

open Bundle Module Uniruledness.AppendixA
open scoped ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev J := Fin 3 × Fin 2

theorem exceptionalWallComplexToReal_axis (a : J) :
    exceptionalWallComplexToReal (exceptionalWallComplexAxis a) = exceptionalWallRealBasis a := by
  rw [exceptionalWallComplexToReal_apply]
  funext b
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  by_cases hk : k = i
  · subst k
    fin_cases j <;> fin_cases l <;>
      simp [exceptionalWallRealCoordinates, exceptionalWallComplexAxis, exceptionalWallRealBasis,
        Pi.basisFun_apply, Pi.single_apply]
  · simp [exceptionalWallRealCoordinates, exceptionalWallComplexAxis, exceptionalWallRealBasis,
      Pi.basisFun_apply, Pi.single_apply, hk, Ne.symm hk]

private def exceptionalWallComplexAxisBasis : Basis J ℝ V :=
  exceptionalWallRealBasis.map exceptionalWallComplexToReal.symm.toLinearEquiv

private theorem exceptionalWallComplexAxisBasis_apply (a : J) :
    exceptionalWallComplexAxisBasis a = exceptionalWallComplexAxis a := by
  apply exceptionalWallComplexToReal.injective
  rw [exceptionalWallComplexToReal_axis]
  exact exceptionalWallComplexToReal.apply_symm_apply _

private theorem normalizationExceptionalWallAffineDerivative_isInvertible (e : Fin 2) (z : ℂ) :
    letI := normalizationComplexAnalyticChartedSpace
    (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex (wallChart 0 e))
      (normalizationExceptionalWallAffineLift e z)).IsInvertible :=
  normalizationProjectionInVertex_mfderiv_isInvertible (wallChart 0 e)
    (normalizationExceptionalWallAffineLift e z) (normalizationExceptionalWallAffineLift_unramified e z)
    (wallComplexAffineAxis 0 e z) (normalizationExceptionalWallAffineLift_projection e z)

private def normalizationExceptionalWallAffineTangentEquiv (e : Fin 2) (z : ℂ) :
    letI := normalizationComplexAnalyticChartedSpace
    TangentSpace (𝓘(ℂ, V)) (normalizationExceptionalWallAffineLift e z) ≃L[ℂ] V :=
  (normalizationExceptionalWallAffineDerivative_isInvertible e z).choose

/-- The real tangent basis obtained by inverting the fixed vertex
projection and taking the real and imaginary coordinate axes. -/
def normalizationExceptionalWallAffineBasis (e : Fin 2) (z : ℂ) :
    letI := normalizationComplexAnalyticChartedSpace
    Basis J ℝ (TangentSpace (𝓘(ℂ, V)) (normalizationExceptionalWallAffineLift e z)) :=
  exceptionalWallComplexAxisBasis.map
    ((normalizationExceptionalWallAffineTangentEquiv e z).symm.restrictScalars ℝ).toLinearEquiv

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationExceptionalWallAffineBasis_apply (e : Fin 2) (z : ℂ) (a : J) :
    letI := normalizationComplexAnalyticChartedSpace
    normalizationExceptionalWallAffineBasis e z a =
      (normalizationProjectionInVertex_inverseTangent (wallChart 0 e)
        (normalizationExceptionalWallAffineLift e z, exceptionalWallComplexAxis a)).2 := by
  letI := normalizationComplexAnalyticChartedSpace
  let T := normalizationExceptionalWallAffineTangentEquiv e z
  have hT : (T : TangentSpace (𝓘(ℂ, V)) (normalizationExceptionalWallAffineLift e z) →L[ℂ] V) =
      mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex (wallChart 0 e))
        (normalizationExceptionalWallAffineLift e z) :=
    (normalizationExceptionalWallAffineDerivative_isInvertible e z).choose_spec
  change T.symm (exceptionalWallComplexAxisBasis a) =
    (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex (wallChart 0 e))
      (normalizationExceptionalWallAffineLift e z)).inverse (exceptionalWallComplexAxis a)
  rw [exceptionalWallComplexAxisBasis_apply, ← hT, ContinuousLinearMap.inverse_equiv] <;> rfl

/-- The six real basis vectors vary continuously in the tangent bundle. -/
theorem normalizationExceptionalWallAffineBasis_continuous (e : Fin 2) (a : J) :
    letI := normalizationComplexAnalyticChartedSpace
    letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
    Continuous (fun z : ℂ =>
      (⟨normalizationExceptionalWallAffineLift e z, normalizationExceptionalWallAffineBasis e z a⟩ :
        TangentBundle (𝓘(ℂ, V)) normalizationComplexPoints)) := by
  letI := normalizationComplexAnalyticChartedSpace
  letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
  simpa only [normalizationExceptionalWallAffineBasis_apply] using
    normalizationExceptionalWall_affineFrame_continuous e (exceptionalWallComplexAxis a)

end

end Uniruledness.AbelianCover
