import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Instances.Matrix
import Uniruledness.AbelianCover.ExceptionalWallGramMetric
import Uniruledness.AbelianCover.NormalizationExceptionalWallDiscs
import Uniruledness.AbelianCover.NormalizationExceptionalWallSpinObstruction
import Uniruledness.AbelianCover.NormalizationUnramifiedInverseTangent

/-!
# Restricting a continuous tangent metric to the exceptional wall
-/

namespace Uniruledness.AbelianCover

open Bundle Matrix Module Uniruledness.AppendixA
open scoped ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev J := Fin 3 × Fin 2
private abbrev E := J → ℝ
private abbrev D := Metric.closedBall (0 : ℂ) 1
private abbrev S := Metric.sphere (0 : ℂ) 1

local instance wallTangentMetricCharts : ChartedSpace V normalizationComplexPoints := normalizationComplexAnalyticChartedSpace
local instance wallTangentMetricIsComplexManifold : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold

private abbrev TB := TangentBundle (𝓘(ℂ, V)) normalizationComplexPoints

/-- Two tangent vectors at the same point of the actual normalization. -/
abbrev NormalizationTangentPairs :=
  {p : TB × TB // p.1.proj = p.2.proj}

/-- A continuous positive definite real scalar product on the
normalization's tangent bundle. -/
structure NormalizationContinuousTangentMetric where
  inner : normalizationComplexPoints → LinearMap.BilinForm ℝ V
  symmetric : ∀ q v w, inner q v w = inner q w v
  positive : ∀ q v, v ≠ 0 → 0 < inner q v v
  continuous : Continuous (fun p : NormalizationTangentPairs => inner p.val.1.proj p.val.1.2 p.val.2.2)

/-- The unnormalized projection frame as a linear map into the actual
tangent space. -/
def normalizationWallRawFrame (e : Fin 2) (z : D) : E →ₗ[ℝ] V :=
  let A := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex (wallChart 0 e))
    (normalizationExceptionalWallAffineLift e z.val)
  (A.inverse.toLinearMap.restrictScalars ℝ).comp exceptionalWallComplexToReal.symm.toLinearEquiv.toLinearMap

private theorem normalizationWallRawFrame_injective (e : Fin 2) (z : D) :
    Function.Injective (normalizationWallRawFrame e z) := by
  let q := normalizationExceptionalWallAffineLift e z.val
  let i := wallChart 0 e
  let A := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex i) q
  have hA : A.IsInvertible := normalizationProjectionInVertex_mfderiv_isInvertible i q
    (normalizationExceptionalWallAffineLift_unramified e z.val)
    (wallComplexAffineAxis 0 e z.val) (normalizationExceptionalWallAffineLift_projection e z.val)
  exact hA.inverse.injective.comp exceptionalWallComplexToReal.symm.injective

private theorem normalizationWallRawFrame_single (e : Fin 2) (z : D) (a : J) :
    (⟨normalizationExceptionalWallAffineLift e z.val, normalizationWallRawFrame e z (Pi.single a 1)⟩ : TB) =
      normalizationProjectionInVertex_inverseTangent (wallChart 0 e)
        (normalizationExceptionalWallAffineLift e z.val, exceptionalWallComplexAxis a) := by
  have hAxis : exceptionalWallComplexToReal (exceptionalWallComplexAxis a) = Pi.single a 1 := by
    rw [exceptionalWallComplexToReal_axis]
    simp [exceptionalWallRealBasis, Pi.basisFun_apply]
  have hIn : exceptionalWallComplexToReal.symm (Pi.single a 1) = exceptionalWallComplexAxis a := by
    rw [← hAxis, exceptionalWallComplexToReal.symm_apply_apply]
  change (⟨_, (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex (wallChart 0 e))
    (normalizationExceptionalWallAffineLift e z.val)).inverse
      (exceptionalWallComplexToReal.symm (Pi.single a 1))⟩ : TB) = _
  rw [hIn] <;> rfl

private def normalizationWallGramBilin (g : NormalizationContinuousTangentMetric) (e : Fin 2) (z : D) :
    LinearMap.BilinForm ℝ E :=
  (g.inner (normalizationExceptionalWallAffineLift e z.val)).comp
    (normalizationWallRawFrame e z) (normalizationWallRawFrame e z)

private def normalizationWallGramMatrix (g : NormalizationContinuousTangentMetric) (e : Fin 2) (z : D) :
    Matrix J J ℝ :=
  (normalizationWallGramBilin g e z).toMatrix'

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationWallGramMatrix_continuous (g : NormalizationContinuousTangentMetric) (e : Fin 2) :
    Continuous (normalizationWallGramMatrix g e) := by
  apply continuous_matrix
  intro a b
  have hVector (j : J) : Continuous (fun z : D =>
      (⟨normalizationExceptionalWallAffineLift e z.val, normalizationWallRawFrame e z (Pi.single j 1)⟩ : TB)) := by
    simp only [normalizationWallRawFrame_single]
    exact (normalizationExceptionalWall_affineFrame_continuous e (exceptionalWallComplexAxis j)).comp
      continuous_subtype_val
  let t : C(D, NormalizationTangentPairs) :=
    ⟨fun z => ⟨(⟨_, normalizationWallRawFrame e z (Pi.single a 1)⟩,
      ⟨normalizationExceptionalWallAffineLift e z.val, normalizationWallRawFrame e z (Pi.single b 1)⟩), rfl⟩,
      ((hVector a).prodMk (hVector b)).subtype_mk _⟩
  simp only [normalizationWallGramMatrix, LinearMap.BilinForm.toMatrix'_apply]
  exact g.continuous.comp t.continuous

private theorem normalizationWallGramMatrix_posDef (g : NormalizationContinuousTangentMetric)
    (e : Fin 2) (z : D) : (normalizationWallGramMatrix g e z).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, normalizationWallGramMatrix,
      LinearMap.BilinForm.toMatrix'_apply, normalizationWallGramBilin, LinearMap.BilinForm.comp_apply]
    exact g.symmetric _ _ _
  · intro x hx
    rw [show star x = x by funext j; simp [Pi.star_apply], ← Matrix.toBilin'_apply',
      normalizationWallGramMatrix, Matrix.toBilin'_toMatrix']
    apply g.positive
    intro he
    exact hx ((normalizationWallRawFrame_injective e z) (he.trans (map_zero _).symm))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationWallRawFrame_eq_on_equator (z : S) :
    normalizationWallRawFrame 0 (exceptionalWallLeftBoundary z) =
      (normalizationWallRawFrame 1 (exceptionalWallRightBoundary z)).comp (exceptionalWallEquatorMatrix z).mulVecLin := by
  let q := normalizationExceptionalWallAffineLift 0 z.val
  let A := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 4) q
  let B := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 5) q
  let R := exceptionalWallComplexToReal
  have hA : A.IsInvertible := normalizationProjectionInVertex_mfderiv_isInvertible 4 q
    (normalizationExceptionalWallAffineLift_unramified 0 z.val) (![0, 0, z.val] : V)
    ((normalizationExceptionalWallAffineLift_projection 0 z.val).trans (exceptionalWallBase_left z.val))
  have hB' := normalizationProjectionInVertex_mfderiv_isInvertible 5
    (normalizationExceptionalWallAffineLift 1 (exceptionalWallRightBoundary z).val)
    (normalizationExceptionalWallAffineLift_unramified 1 _) (![0, 0, (exceptionalWallRightBoundary z).val] : V)
    ((normalizationExceptionalWallAffineLift_projection 1 _).trans (exceptionalWallBase_right _))
  rw [← normalizationExceptionalWallBoundaries_agree z] at hB'
  have hB : B.IsInvertible := hB'
  have hz : z.val ≠ 0 := by
    intro hz
    have hn : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.property
    simpa [hz] using hn
  have hDiff : (B : V →L[ℂ] V) = (toricExceptionalWallDerivative z.val).comp A :=
    normalizationExceptionalWall_projectionCoordinates_mfderiv z.val hz
  apply LinearMap.ext
  intro u
  change A.inverse (R.symm u) =
    (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 5)
      (normalizationExceptionalWallAffineLift 1 (exceptionalWallRightBoundary z).val)).inverse
        (R.symm (exceptionalWallEquatorMatrix z *ᵥ u))
  rw [← normalizationExceptionalWallBoundaries_agree z]
  apply hB.injective
  change B (A.inverse (R.symm u)) = B (B.inverse (R.symm (exceptionalWallEquatorMatrix z *ᵥ u)))
  rw [hB.self_apply_inverse, hDiff]
  change toricExceptionalWallDerivative z.val (A (A.inverse (R.symm u))) = _
  rw [hA.self_apply_inverse]
  apply R.injective
  rw [R.apply_symm_apply]
  have hMul := exceptionalWallEquatorMatrix_mulVec z (R.symm u)
  change exceptionalWallEquatorMatrix z *ᵥ R (R.symm u) =
    R (toricExceptionalWallDerivative z.val (R.symm u)) at hMul
  rw [R.apply_symm_apply] at hMul
  exact hMul.symm

/-- A continuous tangent metric determines compatible positive Gram
matrices on the two exceptional-wall discs. -/
def NormalizationContinuousTangentMetric.exceptionalWallGram (g : NormalizationContinuousTangentMetric) :
    ExceptionalWallGramMetric where
  gram e := ⟨normalizationWallGramMatrix g e, normalizationWallGramMatrix_continuous g e⟩
  positive := normalizationWallGramMatrix_posDef g
  boundary z := by
    change normalizationWallGramMatrix g 0 (exceptionalWallLeftBoundary z) =
      (exceptionalWallEquatorMatrix z)ᴴ * normalizationWallGramMatrix g 1 (exceptionalWallRightBoundary z) *
        exceptionalWallEquatorMatrix z
    let U := exceptionalWallEquatorMatrix z
    let T := U.mulVecLin
    have hT : T.toMatrix' = U := by
      change U.mulVecLin.toMatrix' = U
      rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
    have hComp : normalizationWallGramBilin g 0 (exceptionalWallLeftBoundary z) =
        (normalizationWallGramBilin g 1 (exceptionalWallRightBoundary z)).comp T T := by
      ext v w
      simp only [normalizationWallGramBilin, LinearMap.BilinForm.comp_apply,
        normalizationExceptionalWallBoundaries_agree z, normalizationWallRawFrame_eq_on_equator z,
        LinearMap.comp_apply, T, U]
    rw [normalizationWallGramMatrix, hComp, LinearMap.BilinForm.toMatrix'_comp, hT]
    rfl

theorem NormalizationContinuousTangentMetric.exceptionalWallGram_apply
    (g : NormalizationContinuousTangentMetric) (e : Fin 2) (z : D) :
    g.exceptionalWallGram.gram e z =
      ((g.inner (normalizationExceptionalWallAffineLift e z.val)).comp
        (normalizationWallRawFrame e z) (normalizationWallRawFrame e z)).toMatrix' :=
  rfl

end

end Uniruledness.AbelianCover
