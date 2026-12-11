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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 26000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationWallFrames_are_ambient (g : NormalizationContinuousTangentMetric)
    (p : NormalizationExceptionalWallOrientedFrames g.exceptionalWallGram) :
    ∃ w : NormalizationAmbientOrientedFrames g, w.val = p.val := by
  obtain ⟨⟨r, v⟩, hBase, e, z, hq, hM, hMdet⟩ := p
  change ∃ w : NormalizationAmbientOrientedFrames g, w.val = (r, v)
  let q := normalizationExceptionalWallAffineLift e z.val
  let i := wallChart 0 e
  let M := normalizationExceptionalWallFrameMatrix i q (fun a => (v a).2)
  let M₀ := normalizationExceptionalWallFrameMatrix i r (fun a => (v a).2)
  have hEq : M₀ = M := congrArg (fun u => normalizationExceptionalWallFrameMatrix i u (fun a => (v a).2)) hq
  have hM₁ : Mᴴ * g.exceptionalWallGram.gram e z * M = 1 := by
    change M₀ᴴ * g.exceptionalWallGram.gram e z * M₀ = 1 at hM
    rw [← hEq]
    exact hM
  have hM₂ : 0 < M.det :=
    Eq.mp (congrArg (fun G : Matrix J J ℝ => 0 < G.det) hEq) hMdet
  let A := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex i) q
  let R := exceptionalWallComplexToReal
  let F := normalizationRawFrameLinear (q, v)
  let B := normalizationWallRawFrame e z
  let D : V →ₗ[ℝ] E := R.toLinearEquiv.toLinearMap.comp (A.toLinearMap.restrictScalars ℝ)
  have hA : A.IsInvertible := normalizationProjectionInVertex_mfderiv_isInvertible i q
    (normalizationExceptionalWallAffineLift_unramified e z.val)
    (wallComplexAffineAxis 0 e z.val) (normalizationExceptionalWallAffineLift_projection e z.val)
  have hDF : D.comp F = M.mulVecLin := by
    apply exceptionalWallRealBasis.ext
    intro a
    change D (F (exceptionalWallRealBasis a)) = M *ᵥ exceptionalWallRealBasis a
    have ha : exceptionalWallRealBasis a = Pi.single a 1 := by simp [exceptionalWallRealBasis, Pi.basisFun_apply]
    rw [ha, Matrix.mulVec_single_one, normalizationRawFrameLinear_single]
    rfl
  have hF : F = B.comp M.mulVecLin := by
    rw [← hDF]
    apply LinearMap.ext
    intro u
    change F u = A.inverse (R.symm (R (A (F u))))
    rw [R.symm_apply_apply, hA.inverse_apply_self]
  have hT : M.mulVecLin.toMatrix' = M := by
    rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have hFrameGram : ((g.inner q).comp F F).toMatrix' = 1 := by
    rw [hF]
    have hComp : (g.inner q).comp (B.comp M.mulVecLin) (B.comp M.mulVecLin) =
        ((g.inner q).comp B B).comp M.mulVecLin M.mulVecLin := rfl
    rw [hComp, LinearMap.BilinForm.toMatrix'_comp, hT, ← g.exceptionalWallGram_apply e z]
    have hStar : Mᴴ = Mᵀ := by ext a b; simp
    rw [← hStar]
    exact hM₁
  have hOrtho (a b : J) : g.inner q (v a).2 (v b).2 = (1 : Matrix J J ℝ) a b := by
    have h := congrArg (fun G : Matrix J J ℝ => G a b) hFrameGram
    simp only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.BilinForm.comp_apply,
      F, normalizationRawFrameLinear_single] at h
    exact h
  have hRB : (R.toLinearEquiv.toLinearMap.comp B).det =
      (A.inverse.toLinearMap.restrictScalars ℝ).det :=
    LinearMap.det_conj (A.inverse.toLinearMap.restrictScalars ℝ) R.toLinearEquiv
  have hMD : M.mulVecLin.det = M.det := by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
  have hOrientation : 0 < normalizationRawFrameOrientation (q, v) := by
    change 0 < (R.toLinearEquiv.toLinearMap.comp F).det
    rw [hF, ← LinearMap.comp_assoc, LinearMap.det_comp, hRB, hMD]
    exact mul_pos (complexTangentLinearMap_real_det_pos hA.inverse) hM₂
  exact ⟨⟨(q, v), fun a => (hBase a).trans hq, hOrtho, hOrientation⟩, Prod.ext hq.symm rfl⟩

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
