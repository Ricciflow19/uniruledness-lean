import Uniruledness.AbelianCover.ClosedProjectiveProductComplexPoints
import Uniruledness.AbelianCover.NormalizationCubicProjectiveCharts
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
private abbrev L := KummerField (hBranchRatio ℂ)
private abbrev d := extensionToNormalization (toricScheme ℂ) L
private abbrev f := pullback.fst (polynomialProjectiveStructureMap I ℂ)
  (polynomialProjectiveStructureMap J ℂ)
private abbrev g := pullback.snd (polynomialProjectiveStructureMap I ℂ)
  (polynomialProjectiveStructureMap J ℂ)

/-- The normalization in the product of the toric and branch projective spaces. -/
def normalizationComplexProjectiveEmbedding : Z ⟶ SegreSource ℂ I J :=
  Classical.choose (hBranchNormalization_has_absoluteProjectiveProductEmbedding_withGenericPoint ℂ
    hBranchComplexCubeRoot_primitive)

instance normalizationComplexProjectiveEmbedding_isClosedImmersion :
    IsClosedImmersion normalizationComplexProjectiveEmbedding :=
  (Classical.choose_spec (hBranchNormalization_has_absoluteProjectiveProductEmbedding_withGenericPoint ℂ
    hBranchComplexCubeRoot_primitive)).1

theorem normalizationComplexProjectiveEmbedding_comp_fst :
    normalizationComplexProjectiveEmbedding ≫ f = n ≫ p :=
  (Classical.choose_spec (hBranchNormalization_has_absoluteProjectiveProductEmbedding_withGenericPoint ℂ
    hBranchComplexCubeRoot_primitive)).2.1

private theorem normalizationComplexProjectiveEmbedding_over_ground :
    normalizationComplexProjectiveEmbedding ≫ f ≫ polynomialProjectiveStructureMap I ℂ = z := by
  let b := polynomialProjectiveStructureMap I ℂ
  calc
    _ = (normalizationComplexProjectiveEmbedding ≫ f) ≫ b := (Category.assoc _ _ _).symm
    _ = (n ≫ p) ≫ b := congrArg (fun j => j ≫ b) normalizationComplexProjectiveEmbedding_comp_fst
    _ = n ≫ p ≫ b := Category.assoc n p b
    _ = z := congrArg (fun j => n ≫ j) (toricProjectiveEmbedding_comp_structureMap ℂ)

/-- The second component of the embedding records the projective branch radicals. -/
def normalizationComplexBranchMap : Z ⟶ branchProjectiveSpace ℂ :=
  normalizationComplexProjectiveEmbedding ≫ g

theorem normalizationComplexBranchMap_over_ground :
    normalizationComplexBranchMap ≫ branchProjectiveStructureMap ℂ = z := by
  let b := polynomialProjectiveStructureMap J ℂ
  calc
    _ = normalizationComplexProjectiveEmbedding ≫ g ≫ b := Category.assoc _ _ _
    _ = normalizationComplexProjectiveEmbedding ≫ f ≫ polynomialProjectiveStructureMap I ℂ :=
      congrArg (fun j => normalizationComplexProjectiveEmbedding ≫ j) pullback.condition.symm
    _ = z := normalizationComplexProjectiveEmbedding_over_ground

theorem normalizationComplexBranchMap_at_genericPoint :
    d ≫ normalizationComplexBranchMap = hBranchNormalization_genericProjectivePoint ℂ
      hBranchComplexCubeRoot_primitive :=
  (Classical.choose_spec (hBranchNormalization_has_absoluteProjectiveProductEmbedding_withGenericPoint ℂ
    hBranchComplexCubeRoot_primitive)).2.2

/-- Actual complex points of the normalization in their product projective topology. -/
abbrev normalizationComplexPoints := projectiveProductComplexPointImage normalizationComplexProjectiveEmbedding

/-- The product model is identified with complex-valued morphisms of schemes. -/
def normalizationComplexPointEquiv : complexSchemePoints z ≃ normalizationComplexPoints :=
  projectiveProductComplexPointImageEquiv z normalizationComplexProjectiveEmbedding
    normalizationComplexProjectiveEmbedding_over_ground

/-- The scheme point associated to a complex point evaluates to the
given projective pair under the normalization embedding. -/
theorem normalizationComplexPointEquiv_symm_comp (q : normalizationComplexPoints) :
    (normalizationComplexPointEquiv.symm q).val ≫ normalizationComplexProjectiveEmbedding =
      complexProjectiveProductPoint q.val :=
  projectiveProductComplexPointImageEquiv_symm_comp z normalizationComplexProjectiveEmbedding
    normalizationComplexProjectiveEmbedding_over_ground q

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

/-- The complex point coordinates using the toric base as the first space. -/
def normalizationComplexPointCoordinates (q : normalizationComplexPoints) :
    toricComplexPoints × ℙ ℂ (J → ℂ) :=
  (normalizationComplexProjection q, q.val.2)

theorem normalizationComplexPointCoordinates_isEmbedding :
    IsEmbedding normalizationComplexPointCoordinates := by
  let v : toricComplexPoints × ℙ ℂ (J → ℂ) → ℙ ℂ (I → ℂ) × ℙ ℂ (J → ℂ) :=
    fun q => (q.1.val, q.2)
  have hv : Continuous v := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have h : Continuous normalizationComplexPointCoordinates :=
    normalizationComplexProjection_continuous.prodMk (continuous_snd.comp continuous_subtype_val)
  exact IsEmbedding.of_comp h hv (show IsEmbedding (v ∘ normalizationComplexPointCoordinates) from
    IsEmbedding.subtypeVal)

theorem normalizationComplexProjection_isClosedMap : IsClosedMap normalizationComplexProjection := by
  letI : T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I
  exact normalizationComplexProjection_continuous.isClosedMap

end

end Uniruledness.AbelianCover
