import Uniruledness.AbelianCover.ClosedProjectiveProductComplexPoints
import Uniruledness.AbelianCover.ToricComplexSimpleConnectedness

/-!
# The finite normalization map on complex points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

local instance complexProjectionBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance complexProjectionBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev I := ToricHomogeneousIndex
private abbrev J := Fin 4
private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev p := toricProjectiveEmbedding ℂ
private abbrev z := n ≫ toricStructureMap ℂ
private abbrev f := pullback.fst (polynomialProjectiveStructureMap I ℂ)
  (polynomialProjectiveStructureMap J ℂ)

/-- The normalization in the product of the toric and branch projective spaces. -/
def normalizationComplexProjectiveEmbedding : Z ⟶ SegreSource ℂ I J :=
  Classical.choose (hBranchNormalization_has_absoluteProjectiveProductEmbedding ℂ
    hBranchComplexCubeRoot_primitive)

instance normalizationComplexProjectiveEmbedding_isClosedImmersion :
    IsClosedImmersion normalizationComplexProjectiveEmbedding :=
  (Classical.choose_spec (hBranchNormalization_has_absoluteProjectiveProductEmbedding ℂ
    hBranchComplexCubeRoot_primitive)).1

theorem normalizationComplexProjectiveEmbedding_comp_fst :
    normalizationComplexProjectiveEmbedding ≫ f = n ≫ p :=
  (Classical.choose_spec (hBranchNormalization_has_absoluteProjectiveProductEmbedding ℂ
    hBranchComplexCubeRoot_primitive)).2

/-- Actual complex points of the normalization in their product projective topology. -/
abbrev normalizationComplexPoints := projectiveProductComplexPointImage normalizationComplexProjectiveEmbedding

/-- The product model is identified with complex-valued morphisms of schemes. -/
def normalizationComplexPointEquiv : complexSchemePoints z ≃ normalizationComplexPoints :=
  projectiveProductComplexPointImageEquiv z normalizationComplexProjectiveEmbedding (by
    rw [← Category.assoc, normalizationComplexProjectiveEmbedding_comp_fst, Category.assoc,
      toricProjectiveEmbedding_comp_structureMap])

instance normalizationComplexPoints_compactSpace : CompactSpace normalizationComplexPoints :=
  isCompact_iff_compactSpace.mp (projectiveProductComplexPointImage_isCompact
    normalizationComplexProjectiveEmbedding)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the projective product model, the normalization morphism is first projection. -/
def normalizationComplexProjection (q : normalizationComplexPoints) : toricComplexPoints := by
  refine ⟨q.val.1, ?_⟩
  obtain ⟨x, hx⟩ := q.property
  refine ⟨x ≫ n, ?_⟩
  have h := congrArg (fun t : C ⟶ SegreSource ℂ I J => t ≫ f) hx
  rw [Category.assoc, normalizationComplexProjectiveEmbedding_comp_fst, ← Category.assoc] at h
  rwa [complexProjectiveProductPoint, pullback.lift_fst] at h

theorem normalizationComplexProjection_continuous : Continuous normalizationComplexProjection :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem normalizationComplexProjection_isClosedMap : IsClosedMap normalizationComplexProjection := by
  letI : T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I
  exact normalizationComplexProjection_continuous.isClosedMap

end

end Uniruledness.AbelianCover
