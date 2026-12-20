import Uniruledness.AbelianCover.UnframedTangentSphereThroughOpenEmbedding
import Uniruledness.AbelianCover.NormalizationStableWallProjectionObstruction
import Uniruledness.AbelianCover.NormalizationStableWallRealTangentFrame

/-! The actual exceptional sphere in the normalization has
nontrivial tangent framing in real rank six, as witnessed by its
odd clutching loop. -/

namespace Uniruledness.AbelianCover

open Bundle CliffordAlgebra Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev J := 𝓘(ℝ, V)
private abbrev D := closedBall (0 : ℂ) 1

/-- Six columns indexed by the real and imaginary parts of the
three complex tangent coordinates. -/
abbrev NormalizationTangentFrameIndex := (Fin 3 × Fin 2) ⊕ Empty

private abbrev C₀ := EuclideanSpace ℝ NormalizationTangentFrameIndex
private abbrev A₀ := CliffordAlgebra (negativeInnerProductForm C₀)

local instance normalizationOddProjectionGroup : NormedAddCommGroup A₀ :=
  euclideanCliffordNormedGroup C₀
local instance normalizationOddProjectionSpace : NormedSpace ℝ A₀ :=
  euclideanCliffordNormedSpace C₀
local instance normalizationOddProjectionCharted : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace
local instance normalizationOddProjectionSmooth : IsManifold J ω Z :=
  normalizationComplexPoints_isRealManifold

private abbrev E₆ := EuclideanSpace ℝ (Fin 6)
private abbrev K := 𝓘(ℝ, E₆)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace E₆ X] [IsManifold K ∞ X]

set_option maxHeartbeats 8500000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- Every compact smooth six-dimensional mark identified with the
normalization has a sphere with nontrivial tangent framing,
carried by the actual exceptional wall. -/
theorem normalization_diffeomorphic_mark_has_unframed_tangent_sphere
    (T : Z ≃ₘ^∞⟮J, K⟯ X) :
    HasUnframedTangentSphere (V := E₆) (W := X) NormalizationTangentFrameIndex := by
  let t : C(Z, X) := ⟨T, T.continuous⟩
  let F := t.comp normalizationExceptionalWallSphere
  let z₀ := F OnePoint.infty
  have hRank : finrank ℝ E₆ = Fintype.card NormalizationTangentFrameIndex := by
    rw [finrank_euclideanSpace_fin]
    simp [NormalizationTangentFrameIndex]
  obtain ⟨m, e, he, hEmb, hImm⟩ := exists_embedding_euclidean_of_compact (I := K) (M := X)
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨P, hP⟩ := exists_based_tangent_projection_of_immersion
    (J := NormalizationTangentFrameIndex) hRank e he hImm z₀
  let G (z : X) : TangentSpace K z →ₗ[ℝ] E := (mvfderiv K e z).toLinearMap
  let L (z : Z) : (V × (Empty → ℝ)) →ₗ[ℝ] E := (G (T z)).comp
    ((mfderiv J K T z).toLinearMap.comp (LinearMap.fst ℝ V (Empty → ℝ)))
  have hL (z : Z) : Injective (L z) := by
    obtain ⟨D₀, hD₀⟩ := (T.isLocalDiffeomorph z).isInvertible_mfderiv (by simp)
    intro u v h
    apply Prod.ext
    · have heq := (hImm (T z)) h
      change mfderiv J K T z u.1 = mfderiv J K T z v.1 at heq
      rw [← hD₀] at heq
      exact D₀.injective heq
    · exact Subsingleton.elim _ _
  have hRange (z : Z) : (L z).range ≤ (P.projector (t z)).toLinearMap.range := by
    rintro _ ⟨w, rfl⟩
    rw [hP]
    exact ⟨mfderiv J K T z w.1, rfl⟩
  have hG : Continuous (fun v : TangentBundle K X => G v.proj v.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous.comp
      (he.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)))
  have hT := T.contMDiff.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hFrame (k : Fin 2) : Continuous (normalizationProjectedWallRawFrame (K := Empty) L k) := by
    apply continuous_pi
    intro j
    exact hG.comp (hT.comp (normalizationStableWallRawFrame_realTangent_continuous (K := Empty) k j))
  let u : sphere (0 : C₀) 1 :=
    ⟨EuclideanSpace.single (Sum.inl (0, 0)) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hOdd := normalizationStableWall_projectionSpinSign_ne_one (K := Empty)
    t P u L hL hRange hFrame
  have hJ : 3 ≤ Fintype.card NormalizationTangentFrameIndex := by simp [NormalizationTangentFrameIndex]
  refine ⟨m, e, he, hEmb, hImm, F, ?_⟩
  rintro ⟨v, hv, hSpan⟩
  apply hOdd
  apply (P.sphereSpinSign_eq_one_iff_unbased_frame u hJ F (rfl : F OnePoint.infty = z₀)).mpr
  exact ⟨v, hv, fun w => (hSpan w).trans (hP _).symm⟩

end

end Uniruledness.AbelianCover
