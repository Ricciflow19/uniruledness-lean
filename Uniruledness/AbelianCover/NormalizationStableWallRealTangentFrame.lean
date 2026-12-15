import Uniruledness.AbelianCover.NormalizationStableWallRawFrame
import Uniruledness.AbelianCover.NormalizationRealManifold
import Uniruledness.AbelianCover.RestrictComplexTangentTopology

/-! The actual stabilized wall columns are continuous sections along
the two discs in the real tangent bundle of the normalization. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Set Uniruledness.AppendixA
open scoped ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev J := Fin 3 × Fin 2
private abbrev D := closedBall (0 : ℂ) 1
private abbrev Z := normalizationComplexPoints

local instance normalizationWallRealTangentFrameCharts : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace
local instance normalizationWallRealTangentFrameComplexSmooth : IsManifold 𝓘(ℂ, V) ω Z :=
  normalizationComplexPoints_isManifold
local instance normalizationWallRealTangentFrameRealSmooth : IsManifold 𝓘(ℝ, V) ω Z :=
  normalizationComplexPoints_isRealManifold

/-- The actual raw frame columns vary continuously as real tangent
vectors, after restricting scalar multiplication from complex to real. -/
theorem normalizationWallRawFrame_realTangent_continuous (e : Fin 2) (j : J) :
    Continuous (fun z : D => (TotalSpace.mk' V (normalizationExceptionalWallAffineLift e z.val)
      (normalizationWallRawFrame e z (Pi.single j 1)) : TangentBundle 𝓘(ℝ, V) Z)) := by
  have hBase := (normalizationExceptionalWallAffineLift e).continuous.comp (continuous_subtype_val : Continuous (Subtype.val : D → ℂ))
  have hComplex : Continuous (fun z : D => (TotalSpace.mk' V (normalizationExceptionalWallAffineLift e z.val)
      (normalizationWallRawFrame e z (Pi.single j 1)) : TangentBundle 𝓘(ℂ, V) Z)) := by
    simp only [normalizationWallRawFrame_single]
    apply (normalizationProjectionInVertex_inverseTangent_continuousOn (wallChart 0 e)).comp_continuous
      (hBase.prodMk continuous_const)
    intro z
    refine ⟨⟨normalizationExceptionalWallAffineLift_unramified e z.val, ?_⟩, mem_univ _⟩
    rw [toricComplexVertexChart_source]
    change normalizationComplexProjection (normalizationExceptionalWallAffineLift e z.val) ∈
      range (toricComplexVertexMap (wallChart 0 e))
    rw [normalizationExceptionalWallAffineLift_projection]
    exact mem_range_self _
  exact complexTangentToReal_continuous.comp hComplex

variable {K : Type*} [DecidableEq K]

/-- The tangent component of each stabilized raw wall column is
continuous in the real tangent bundle. -/
theorem normalizationStableWallRawFrame_realTangent_continuous (e : Fin 2) (j : J ⊕ K) :
    Continuous (fun z : D => (TotalSpace.mk' V (normalizationExceptionalWallAffineLift e z.val)
      (normalizationStableWallRawFrame e z (Pi.single j 1)).1 : TangentBundle 𝓘(ℝ, V) Z)) := by
  rcases j with j | k
  · have h : (fun i : J => (Pi.single (Sum.inl j : J ⊕ K) (1 : ℝ) : J ⊕ K → ℝ) (Sum.inl i)) = Pi.single j 1 := by
      funext i
      simp [Pi.single_apply]
    change Continuous (fun z : D => (TotalSpace.mk' V (normalizationExceptionalWallAffineLift e z.val)
      (normalizationWallRawFrame e z (fun i : J => (Pi.single (Sum.inl j : J ⊕ K) (1 : ℝ) : J ⊕ K → ℝ) (Sum.inl i))) :
        TangentBundle 𝓘(ℝ, V) Z))
    rw [h]
    exact normalizationWallRawFrame_realTangent_continuous e j
  · have h : (fun i : J => (Pi.single (Sum.inr k : J ⊕ K) (1 : ℝ) : J ⊕ K → ℝ) (Sum.inl i)) = 0 := by
      funext i
      simp [Pi.single_apply]
    change Continuous (fun z : D => (TotalSpace.mk' V (normalizationExceptionalWallAffineLift e z.val)
      (normalizationWallRawFrame e z (fun i : J => (Pi.single (Sum.inr k : J ⊕ K) (1 : ℝ) : J ⊕ K → ℝ) (Sum.inl i))) :
        TangentBundle 𝓘(ℝ, V) Z))
    rw [h]
    simp only [map_zero]
    exact (Bundle.Trivialization.continuous_zeroSection (F := V)
      (E := TangentSpace (M := Z) 𝓘(ℝ, V)) ℝ).comp
      ((normalizationExceptionalWallAffineLift e).continuous.comp continuous_subtype_val)

end

end Uniruledness.AbelianCover
