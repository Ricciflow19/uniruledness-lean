import Mathlib.Topology.VectorBundle.Riemannian
import Uniruledness.AbelianCover.NormalizationExceptionalWallTangentMetric
import Uniruledness.AbelianCover.NormalizationRealTangentBundle

/-!
# Pulling a real Riemannian metric back to the holomorphic tangent bundle
-/

namespace Uniruledness.AbelianCover

open Bundle
open scoped Bundle ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev N := normalizationComplexPoints
private abbrev CR := 𝓘(ℝ, V)
private abbrev CC := 𝓘(ℂ, V)

local instance normalizationMetricPullbackCharts : ChartedSpace V N := normalizationComplexAnalyticChartedSpace
local instance normalizationMetricPullbackIsRealManifold : IsManifold CR ω N := normalizationComplexPoints_isRealManifold
local instance normalizationMetricPullbackIsComplexManifold : IsManifold CC ω N := normalizationComplexPoints_isManifold

private abbrev RT := TangentBundle CR N
private abbrev RV := TangentSpace (M := N) CR

private def normalizationRealMetricBilin (g : ContinuousRiemannianMetric V RV) (x : N) :
    LinearMap.BilinForm ℝ V :=
  let f := g.inner x
  LinearMap.mk₂ ℝ (fun v w => f v w)
    (fun v w u =>
      congrArg (fun L : RV x →L[ℝ] ℝ => L u) (map_add f (show RV x from v) (show RV x from w)))
    (fun a v w => by
      have h := congrArg (fun L : RV x →L[ℝ] ℝ => L w) (map_smul f a (show RV x from v))
      simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using h)
    (fun v w u => map_add (f v) (show RV x from w) (show RV x from u))
    (fun a v w => by
      have h := map_smul (f v) a (show RV x from w)
      simpa only [smul_eq_mul] using h)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationRealMetricBilin_continuous (g : ContinuousRiemannianMetric V RV) :
    Continuous (fun p : NormalizationTangentPairs =>
      normalizationRealMetricBilin g p.val.1.proj p.val.1.2 p.val.2.2) := by
  letI : RiemannianBundle RV := ⟨g.toRiemannianMetric⟩
  let b (p : NormalizationTangentPairs) : N := p.val.1.proj
  let v (p : NormalizationTangentPairs) : RV (b p) := p.val.1.2
  let w (p : NormalizationTangentPairs) : RV (b p) := p.val.2.2
  have hv : Continuous (fun p : NormalizationTangentPairs => (⟨b p, v p⟩ : RT)) :=
    normalizationRealTangentBundleHomeomorph.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hw : Continuous (fun p : NormalizationTangentPairs => (⟨b p, w p⟩ : RT)) := by
    have h := normalizationRealTangentBundleHomeomorph.continuous.comp (continuous_snd.comp
      (continuous_subtype_val : Continuous (Subtype.val : NormalizationTangentPairs → _)))
    convert h using 1
    funext p
    change (⟨b p, w p⟩ : RT) = normalizationRealTangentBundleHomeomorph p.val.2
    rw [normalizationRealTangentBundleHomeomorph_apply]
    match p with
    | ⟨⟨⟨q, v⟩, ⟨r, w⟩⟩, hqr⟩ =>
      change q = r at hqr
      subst r
      rfl
  exact hv.inner_bundle hw

/-- A continuous Riemannian metric on the actual real normalization
is an eligible metric in the exceptional-wall frame argument. -/
def normalizationRealMetricOnComplexTangent (g : ContinuousRiemannianMetric V RV) :
    NormalizationContinuousTangentMetric where
  inner := normalizationRealMetricBilin g
  symmetric := g.symm
  positive := g.pos
  continuous := normalizationRealMetricBilin_continuous g

end

end Uniruledness.AbelianCover
