import Uniruledness.AbelianCover.NormalizationExceptionalWallTangentMetric
import Uniruledness.AbelianCover.NormalizationSpinRestriction

/-!
# The complex normalization is non-Spin
-/

namespace Uniruledness.AbelianCover

open Bundle CliffordAlgebra Matrix Module Set Topology Uniruledness.AppendixA
open scoped ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev J := Fin 3 × Fin 2
private abbrev E := J → ℝ
private abbrev D := Metric.closedBall (0 : ℂ) 1
private abbrev Q := exceptionalWallQuadraticForm

local instance normalizationAmbientFrameCharts : ChartedSpace V normalizationComplexPoints := normalizationComplexAnalyticChartedSpace
local instance normalizationAmbientFrameIsComplexManifold : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold

private abbrev TB := TangentBundle (𝓘(ℂ, V)) normalizationComplexPoints
private abbrev RawFrame := normalizationComplexPoints × (J → TB)

private def normalizationRawFrameLinear (p : RawFrame) : E →ₗ[ℝ] V :=
  exceptionalWallRealBasis.constr ℝ (fun a => (p.2 a).2)

private theorem normalizationRawFrameLinear_single (p : RawFrame) (a : J) :
    normalizationRawFrameLinear p (Pi.single a 1) = (p.2 a).2 := by
  have h : Pi.single a (1 : ℝ) = exceptionalWallRealBasis a := by
    simp [exceptionalWallRealBasis, Pi.basisFun_apply]
  rw [h]
  change (exceptionalWallRealBasis.constr ℝ (fun j => ((p.2 j).2 : V)))
    (exceptionalWallRealBasis a) = _
  exact exceptionalWallRealBasis.constr_basis ℝ _ a

private def normalizationRawFrameOrientation (p : RawFrame) : ℝ :=
  LinearMap.det (exceptionalWallComplexToReal.toLinearEquiv.toLinearMap.comp (normalizationRawFrameLinear p))

/-- Positively oriented orthonormal frames of the whole normalization
for a continuous tangent metric. -/
abbrev NormalizationAmbientOrientedFrames (g : NormalizationContinuousTangentMetric) :=
  {p : RawFrame //
    (∀ a, (p.2 a).proj = p.1) ∧
    (∀ a b, g.inner p.1 (p.2 a).2 (p.2 b).2 = (1 : Matrix J J ℝ) a b) ∧
    0 < normalizationRawFrameOrientation p}

private def normalizationAmbientFrameBase {g : NormalizationContinuousTangentMetric}
    (p : NormalizationAmbientOrientedFrames g) : normalizationComplexPoints :=
  p.val.1

private def normalizationAmbientFrameLinear {g : NormalizationContinuousTangentMetric}
    (p : NormalizationAmbientOrientedFrames g) : E →ₗ[ℝ] V :=
  normalizationRawFrameLinear p.val

private theorem complexTangentLinearMap_real_det_pos {A : V →L[ℂ] V} (hA : A.IsInvertible) :
    0 < (A.toLinearMap.restrictScalars ℝ).det := by
  have hNonzero : A.toLinearMap.det ≠ 0 := by
    intro hZero
    have h := congrArg (fun L : V →L[ℂ] V => L.toLinearMap.det) hA.inverse_comp_self
    change (A.inverse.toLinearMap.comp A.toLinearMap).det = (LinearMap.id : V →ₗ[ℂ] V).det at h
    rw [LinearMap.det_comp, hZero, mul_zero, LinearMap.det_id] at h
    exact zero_ne_one h
  rw [LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq, Complex.normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hNonzero) 2

private def normalizationFrameMatrixCondition (G : Matrix J J ℝ) (i : MaximalChart)
    (q : normalizationComplexPoints) (v : J → TB) : Prop :=
  let M := normalizationExceptionalWallFrameMatrix i q (fun a => (v a).2)
  Mᴴ * G * M = 1 ∧ 0 < M.det

private def normalizationFrameMetricCondition (g : NormalizationContinuousTangentMetric)
    (q : normalizationComplexPoints) (v : J → TB) : Prop :=
  (∀ a b, g.inner q (v a).2 (v b).2 = (1 : Matrix J J ℝ) a b) ∧
    0 < normalizationRawFrameOrientation (q, v)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
set_option linter.constructorNameAsVariable false in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationFrameMetricCondition_of_matrix
    (g : NormalizationContinuousTangentMetric) (q : normalizationComplexPoints) (v : J → TB)
    (A : V →L[ℂ] V) (hA : A.IsInvertible) (M : Matrix J J ℝ)
    (hM : ∀ a b, M a b = exceptionalWallComplexToReal (A (v b).2) a)
    (B : E →ₗ[ℝ] V)
    (hInverse : ∀ u, B u = A.inverse (exceptionalWallComplexToReal.symm u))
    (hGram : Mᴴ * ((g.inner q).comp B B).toMatrix' * M = 1) (hMdet : 0 < M.det) :
    normalizationFrameMetricCondition g q v := by
  let R := exceptionalWallComplexToReal
  let F := normalizationRawFrameLinear (q, v)
  let D := R.toLinearEquiv.toLinearMap.comp (A.toLinearMap.restrictScalars ℝ)
  have hDF : D.comp F = M.mulVecLin := by
    apply exceptionalWallRealBasis.ext
    intro a
    change D (F (exceptionalWallRealBasis a)) = M *ᵥ exceptionalWallRealBasis a
    have ha : exceptionalWallRealBasis a = Pi.single a 1 := by simp [exceptionalWallRealBasis, Pi.basisFun_apply]
    rw [ha, Matrix.mulVec_single_one, normalizationRawFrameLinear_single]
    funext b
    exact (hM b a).symm
  have hF : F = B.comp M.mulVecLin := by
    rw [← hDF]
    apply LinearMap.ext
    intro u
    change F u = B (R (A (F u)))
    rw [hInverse, R.symm_apply_apply, hA.inverse_apply_self]
  have hT : M.mulVecLin.toMatrix' = M := by
    rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have hFrameGram : ((g.inner q).comp F F).toMatrix' = 1 := by
    rw [hF]
    have hComp : (g.inner q).comp (B.comp M.mulVecLin) (B.comp M.mulVecLin) =
        ((g.inner q).comp B B).comp M.mulVecLin M.mulVecLin := rfl
    rw [hComp, LinearMap.BilinForm.toMatrix'_comp, hT]
    have hStar : Mᴴ = Mᵀ := by ext a b; simp
    rw [← hStar]
    exact hGram
  constructor
  · intro a b
    have h := congrArg (fun G : Matrix J J ℝ => G a b) hFrameGram
    simp only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.BilinForm.comp_apply,
      F, normalizationRawFrameLinear_single] at h
    exact h
  · let AReal := A.toLinearMap.restrictScalars ℝ
    let ACoordinate := (R.toLinearEquiv.toLinearMap.comp AReal).comp R.symm.toLinearEquiv.toLinearMap
    have hD : D = ACoordinate.comp R.toLinearEquiv.toLinearMap := by
      apply LinearMap.ext
      intro u
      change R (A u) = R (A (R.symm (R u)))
      rw [R.symm_apply_apply]
    have hMD : (D.comp F).det = M.det := by
      rw [hDF, ← Matrix.toLin'_apply', LinearMap.det_toLin']
    have hAD : ACoordinate.det = AReal.det := LinearMap.det_conj AReal R.toLinearEquiv
    let k := (R.toLinearEquiv.toLinearMap.comp F).det
    have hProduct : AReal.det * k = M.det := by
      rw [← hMD, hD, LinearMap.comp_assoc, LinearMap.det_comp, hAD]
    have hADPos : 0 < AReal.det := complexTangentLinearMap_real_det_pos (A := A) hA
    change 0 < k
    by_contra h
    have hNonpos : AReal.det * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hADPos.le (le_of_not_gt h)
    rw [hProduct] at hNonpos
    exact hMdet.not_ge hNonpos


private def normalizationWallProjectionDerivative (e : Fin 2) (z : D) : V →L[ℂ] V :=
  mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex (wallChart 0 e))
    (normalizationExceptionalWallAffineLift e z.val)

private theorem normalizationWallProjectionDerivative_invertible (e : Fin 2) (z : D) :
    (normalizationWallProjectionDerivative e z).IsInvertible :=
  normalizationProjectionInVertex_mfderiv_isInvertible (wallChart 0 e)
    (normalizationExceptionalWallAffineLift e z.val)
    (normalizationExceptionalWallAffineLift_unramified e z.val)
    (wallComplexAffineAxis 0 e z.val) (normalizationExceptionalWallAffineLift_projection e z.val)

private theorem normalizationWallRawFrame_apply_derivative (e : Fin 2) (z : D) (u : E) :
    normalizationWallRawFrame e z u =
      (normalizationWallProjectionDerivative e z).inverse (exceptionalWallComplexToReal.symm u) :=
  rfl

private theorem normalizationWallMatrix_apply_derivative (e : Fin 2) (z : D)
    (v : J → TB) (a b : J) :
    normalizationExceptionalWallFrameMatrix (wallChart 0 e)
      (normalizationExceptionalWallAffineLift e z.val) (fun j => (v j).2) a b =
        exceptionalWallComplexToReal (normalizationWallProjectionDerivative e z (v b).2) a := by
  rw [exceptionalWallComplexToReal_apply]
  rfl

private theorem normalizationWallFrameGram (g : NormalizationContinuousTangentMetric)
    (e : Fin 2) (z : D) (M : Matrix J J ℝ)
    (h : Mᴴ * g.exceptionalWallGram.gram e z * M = 1) :
    let q := normalizationExceptionalWallAffineLift e z.val
    let B := normalizationWallRawFrame e z
    Mᴴ * ((g.inner q).comp B B).toMatrix' * M = 1 :=
  Eq.mp (congrArg (fun G : Matrix J J ℝ => Mᴴ * G * M = 1)
    (g.exceptionalWallGram_apply e z)) h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
set_option diagnostics true in
private theorem normalizationWallFrameMetricCondition
    (g : NormalizationContinuousTangentMetric) (e : Fin 2) (z : D) (v : J → TB)
    (h : normalizationFrameMatrixCondition (g.exceptionalWallGram.gram e z) (wallChart 0 e)
      (normalizationExceptionalWallAffineLift e z.val) v) :
    normalizationFrameMetricCondition g (normalizationExceptionalWallAffineLift e z.val) v := by
  let q := normalizationExceptionalWallAffineLift e z.val
  let M := normalizationExceptionalWallFrameMatrix (wallChart 0 e) q (fun a => (v a).2)
  change Mᴴ * g.exceptionalWallGram.gram e z * M = 1 ∧ 0 < M.det at h
  exact normalizationFrameMetricCondition_of_matrix g q v
    (normalizationWallProjectionDerivative e z) (normalizationWallProjectionDerivative_invertible e z)
    M (normalizationWallMatrix_apply_derivative e z v) (normalizationWallRawFrame e z)
    (normalizationWallRawFrame_apply_derivative e z) (normalizationWallFrameGram g e z M h.1) h.2

private theorem normalizationWallFrames_are_ambient (g : NormalizationContinuousTangentMetric)
    (p : NormalizationExceptionalWallOrientedFrames g.exceptionalWallGram) :
    ∃ w : NormalizationAmbientOrientedFrames g, w.val = p.val := by
  obtain ⟨⟨r, v⟩, hBase, e, z, hq, hMatrix⟩ := p
  let q := normalizationExceptionalWallAffineLift e z.val
  let P := fun x => normalizationFrameMatrixCondition (g.exceptionalWallGram.gram e z) (wallChart 0 e) x v
  let S := fun x => normalizationFrameMetricCondition g x v
  have hp : P r := hMatrix
  have hPq : P q := Eq.mp (congrArg P hq) hp
  have hSq : S q := normalizationWallFrameMetricCondition g e z v hPq
  have hSr : S r := Eq.mp (congrArg S hq.symm) hSq
  exact ⟨⟨(r, v), hBase, hSr.1, hSr.2⟩, rfl⟩

/-- The oriented wall frames include into the oriented frames of the
normalization for the same metric. -/
def normalizationWallFrameInclusion (g : NormalizationContinuousTangentMetric)
    (p : NormalizationExceptionalWallOrientedFrames g.exceptionalWallGram) :
    NormalizationAmbientOrientedFrames g :=
  ⟨p.val, by
    obtain ⟨w, hw⟩ := normalizationWallFrames_are_ambient g p
    rw [← hw]
    exact w.property⟩

theorem normalizationWallFrameInclusion_isEmbedding (g : NormalizationContinuousTangentMetric) :
    IsEmbedding (normalizationWallFrameInclusion g) := by
  have hAmbient : IsEmbedding ((↑) : NormalizationAmbientOrientedFrames g → RawFrame) :=
    IsEmbedding.subtypeVal
  have hComposite : IsEmbedding ((↑) ∘ normalizationWallFrameInclusion g : _ → RawFrame) :=
    IsEmbedding.subtypeVal
  exact hAmbient.of_comp_iff.mp hComposite

/-- The actual normalization admits no Spin covering, for any
continuous Riemannian metric on its tangent bundle. -/
theorem normalizationComplexPoints_nonspin (g : NormalizationContinuousTangentMetric)
    {Lift : Type*} [TopologicalSpace Lift] (p : Lift → NormalizationAmbientOrientedFrames g)
    (hCover : IsCoveringMap p) (hSurj : Function.Surjective p) :
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ d : C(NormalizationAmbientSpinPairs normalizationAmbientFrameBase p, CliffordAlgebra Q),
      ∃ hSpin : ∀ s, d s ∈ spinGroup Q,
        ∀ s (v : E), normalizationAmbientFrameLinear (p s.val.2)
          (cliffordSpinLinearAction Q exceptionalWallCliffordVector_injective ⟨d s, hSpin s⟩ v) =
            normalizationAmbientFrameLinear (p s.val.1) v :=
  normalization_no_ambientSpinCovering g.exceptionalWallGram normalizationAmbientFrameBase
    normalizationAmbientFrameLinear (normalizationWallFrameInclusion g)
    (normalizationWallFrameInclusion_isEmbedding g) (fun _ => rfl) (fun _ => rfl) p hCover hSurj

end

end Uniruledness.AbelianCover
