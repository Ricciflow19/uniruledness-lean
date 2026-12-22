import Uniruledness.AbelianCover.NormalizationNonspin
import Uniruledness.AbelianCover.NormalizationRiemannianMetricPullback

/-!
# The non-Spin obstruction for the native real tangent bundle
-/

namespace Uniruledness.AbelianCover

open Bundle CliffordAlgebra Matrix Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev N := normalizationComplexPoints
private abbrev I := Fin 3 × Fin 2
private abbrev E := I → ℝ
private abbrev Q := exceptionalWallQuadraticForm
private abbrev CR := 𝓘(ℝ, V)
private abbrev CC := 𝓘(ℂ, V)

local instance realNonspinCharts : ChartedSpace V N := normalizationComplexAnalyticChartedSpace
local instance realNonspinRealManifold : IsManifold CR ω N := normalizationComplexPoints_isRealManifold
local instance realNonspinComplexManifold : IsManifold CC ω N := normalizationComplexPoints_isManifold

private abbrev RT := TangentBundle CR N
private abbrev CT := TangentBundle CC N
private abbrev Metric := ContinuousRiemannianMetric V (TangentSpace (M := N) CR)
private abbrev RawFrame := N × (I → RT)

private def realRawFrameLinear (p : RawFrame) : E →ₗ[ℝ] V :=
  exceptionalWallRealBasis.constr ℝ (fun a => (p.2 a).2)

/-- The oriented orthonormal frames of a native real Riemannian
metric on the actual smooth normalization. -/
abbrev NormalizationRealOrientedFrames (g : Metric) :=
  {p : RawFrame //
    (∀ a, (p.2 a).proj = p.1) ∧
    (∀ a b, g.inner p.1 (p.2 a).2 (p.2 b).2 = (1 : Matrix I I ℝ) a b) ∧
    0 < (exceptionalWallComplexToReal.toLinearEquiv.toLinearMap.comp (realRawFrameLinear p)).det}

/-- The projection from a native real oriented frame to its base. -/
def normalizationRealOrientedFrameBase {g : Metric} (p : NormalizationRealOrientedFrames g) : N :=
  p.val.1

/-- The linear map whose columns are the vectors of a native frame. -/
def normalizationRealOrientedFrameLinear {g : Metric} (p : NormalizationRealOrientedFrames g) :
    E →ₗ[ℝ] V :=
  realRawFrameLinear p.val

private def normalizationRawFramesToReal : (N × (I → CT)) ≃ₜ RawFrame :=
  (Homeomorph.refl N).prodCongr
    (Homeomorph.piCongrRight (fun _ : I => normalizationRealTangentBundleHomeomorph))

/-- Realifying the holomorphic tangent bundle preserves the topology
of oriented frames, their vectors, and the metric relations. -/
def normalizationOrientedFramesToReal (g : Metric) :
    NormalizationAmbientOrientedFrames (normalizationRealMetricOnComplexTangent g) ≃ₜ
      NormalizationRealOrientedFrames g :=
  normalizationRawFramesToReal.subtype (fun _ => Iff.rfl)

/-- The real normalization admits no compatible Spin covering with
respect to any native continuous Riemannian metric. -/
theorem normalizationRealPoints_nonspin (g : Metric)
    {Lift : Type*} [TopologicalSpace Lift] (p : Lift → NormalizationRealOrientedFrames g)
    (hCover : IsCoveringMap p) (hSurj : Function.Surjective p) :
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ d : C(NormalizationAmbientSpinPairs normalizationRealOrientedFrameBase p, CliffordAlgebra Q),
      ∃ hSpin : ∀ s, d s ∈ spinGroup Q,
        ∀ s (v : E), normalizationRealOrientedFrameLinear (p s.val.2)
          (cliffordSpinLinearAction Q exceptionalWallCliffordVector_injective ⟨d s, hSpin s⟩ v) =
            normalizationRealOrientedFrameLinear (p s.val.1) v := by
  let g' := normalizationRealMetricOnComplexTangent g
  let e := normalizationOrientedFramesToReal g
  let i := e ∘ normalizationWallFrameInclusion g'
  exact normalization_no_ambientSpinCovering g'.exceptionalWallGram
    normalizationRealOrientedFrameBase normalizationRealOrientedFrameLinear i
    (e.isEmbedding.comp (normalizationWallFrameInclusion_isEmbedding g'))
    (fun _ => rfl) (fun _ => rfl) p hCover hSurj

end

end Uniruledness.AbelianCover
