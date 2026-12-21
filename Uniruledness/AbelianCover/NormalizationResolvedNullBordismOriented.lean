import Uniruledness.AbelianCover.NormalizationResolvedNullBordismGluing
import Uniruledness.AbelianCover.OrientedConnectedHalfSpaceGluing
import Uniruledness.AbelianCover.PositiveJacobianInterior

/-!
# Orientation and the full original normalization boundary of the glued filling
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev X := NormalizationRealCylinderBlowup
private abbrev Y := NormalizationRealCollaredProjectiveTangent
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationResolvedNullBordism
private abbrev V := Fin 3 → ℂ
private abbrev H := EuclideanHalfSpace (6+1)
private abbrev I := 𝓡∂ (6+1)
private abbrev K := 𝓘(ℝ,V)
private abbrev A := ↥normalizationRealBlowupMinusExceptional
private abbrev B := ↥normalizationRealCollaredProjectiveInterior
private abbrev e := normalizationResolvedNullBordismOverlap

local instance resolvedOrientNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance resolvedOrientNativeSmooth : IsManifold K ω Z := normalizationComplexPoints_isRealManifold
local instance resolvedOrientLeftCharts : ChartedSpace H X := normalizationRealBlowupChartedSpace
local instance resolvedOrientLeftSmooth : IsManifold I ∞ X := normalizationRealBlowup_isManifold
local instance resolvedOrientRightCharts : ChartedSpace H Y := normalizationRealCollaredProjectiveTangentChartedSpace
local instance resolvedOrientRightSmooth : IsManifold I ∞ Y := normalizationRealCollaredProjectiveTangent_isManifold

/-- The global compact gluing has a smooth oriented atlas with its
left original normalization piece smoothly retained and the right
projective cap contributing no further boundary. -/
theorem normalizationResolvedNullBordism_orientedAtlas_exists :
    ∃ A₀ : ChartedSpace H G,
      letI := A₀
      IsManifold I ∞ G ∧ PositiveJacobianAtlas I G ∧
      IsLocalDiffeomorph I I ∞ (openOverlapGlueInl e) ∧
      ∀ y : B, I.IsInteriorPoint (openOverlapGlueInr e y) := by
  have hM := positiveJacobianAtlas_opens_withCorners I normalizationRealBlowup_positiveJacobianAtlas
    normalizationRealBlowupMinusExceptional
  have hN := positiveJacobianAtlas_opens_withCorners I normalizationRealCollaredProjectiveTangent_positiveJacobianAtlas
    normalizationRealCollaredProjectiveInterior
  obtain ⟨A₀,hSmooth,hPos,hLeft,hRight⟩ := exists_oriented_connected_halfSpace_gluing
    (by decide : 1 < 6+1) e normalizationResolvedNullBordismOverlap_spec.2.2.2.2
    normalizationResolvedNullBordismOverlap_spec.2.2.1
    normalizationResolvedNullBordismOverlap_spec.2.2.2.1 hM hN
  letI := A₀
  refine ⟨A₀,hSmooth,hPos,hLeft,fun y => hRight y ?_⟩
  exact I.isInteriorPoint_iff_isInteriorPoint_val.mpr y.property

/-- The chosen smooth oriented charted structure of the actual glued
seven-dimensional filling. -/
@[instance_reducible]
def normalizationResolvedNullBordismChartedSpace : ChartedSpace H G :=
  Classical.choose normalizationResolvedNullBordism_orientedAtlas_exists

local instance resolvedOrientGluedCharts : ChartedSpace H G := normalizationResolvedNullBordismChartedSpace

theorem normalizationResolvedNullBordism_isManifold : IsManifold I ∞ G :=
  (Classical.choose_spec normalizationResolvedNullBordism_orientedAtlas_exists).1

theorem normalizationResolvedNullBordism_positiveJacobianAtlas : PositiveJacobianAtlas I G :=
  (Classical.choose_spec normalizationResolvedNullBordism_orientedAtlas_exists).2.1

theorem normalizationResolvedNullBordism_left_isLocalDiffeomorph :
    IsLocalDiffeomorph I I ∞ (openOverlapGlueInl e) :=
  (Classical.choose_spec normalizationResolvedNullBordism_orientedAtlas_exists).2.2.1

theorem normalizationResolvedNullBordism_right_isInteriorPoint (y : B) :
    I.IsInteriorPoint (openOverlapGlueInr e y) :=
  (Classical.choose_spec normalizationResolvedNullBordism_orientedAtlas_exists).2.2.2 y

local instance resolvedOrientGluedSmooth : IsManifold I ∞ G := normalizationResolvedNullBordism_isManifold

/-- The actual retained outer face lies in the open complement of
the exceptional projective component. -/
theorem normalizationRealBlowupOuterInclusion_retained (z : Z) :
    normalizationRealBlowupOuterInclusion z ∈ normalizationRealBlowupMinusExceptional :=
  fun hz => Set.disjoint_left.mp normalizationRealBlowup_boundary_components_disjoint (mem_range_self z) hz

/-- The original normalization mapped into the final glued compact
oriented seven-manifold. -/
def normalizationResolvedNullBordismOuterInclusion (z : Z) : G :=
  openOverlapGlueInl e ⟨normalizationRealBlowupOuterInclusion z,normalizationRealBlowupOuterInclusion_retained z⟩

theorem normalizationResolvedNullBordismOuterInclusion_continuous :
    Continuous normalizationResolvedNullBordismOuterInclusion :=
  (openOverlapGlueInl_isOpenEmbedding e).continuous.comp
    (normalizationRealBlowupOuterInclusion_contMDiff.continuous.subtype_mk _)

/-- The remaining full actual boundary after gluing is exactly the
original complex normalization. -/
theorem normalizationResolvedNullBordism_boundary_eq :
    I.boundary G = range normalizationResolvedNullBordismOuterInclusion := by
  ext x
  constructor
  · intro hx
    rcases openOverlapGlue_cover e x with ⟨p,rfl⟩ | ⟨q,rfl⟩
    · have hp : I.IsBoundaryPoint p :=
        ((normalizationResolvedNullBordism_left_isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).mpr hx
      have hX : p.val ∈ I.boundary X :=
        ((isLocalDiffeomorph_opensInclusion (I := I) normalizationRealBlowupMinusExceptional p).isBoundaryPoint_iff (by simp)).mp hp
      rw [normalizationRealBlowup_boundary_eq] at hX
      rcases hX with ⟨z,hz⟩ | hn
      · exact ⟨z,congrArg (openOverlapGlueInl e) (Subtype.ext hz)⟩
      · exact (p.property hn).elim
    · exact (((I.isBoundaryPoint_iff_not_isInteriorPoint _).mp hx)
        (normalizationResolvedNullBordism_right_isInteriorPoint q)).elim
  · rintro ⟨z,rfl⟩
    let p : A := ⟨normalizationRealBlowupOuterInclusion z,normalizationRealBlowupOuterInclusion_retained z⟩
    have hp : I.IsBoundaryPoint p :=
      ((isLocalDiffeomorph_opensInclusion (I := I) normalizationRealBlowupMinusExceptional p).isBoundaryPoint_iff
        (by simp)).mpr (normalizationRealBlowupOuterInclusion_isBoundaryPoint z)
    exact ((normalizationResolvedNullBordism_left_isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).mp hp

/-- The smoothly marked original normalization collar transfers through
the retained left open inclusion into the final compact oriented filling. -/
theorem normalizationResolvedNullBordism_exists_markedBoundaryCollar :
    ∃ C : SmoothMarkedBoundaryCollar K I Z G,
      ∀ z, C.zeroSection z = normalizationResolvedNullBordismOuterInclusion z := by
  obtain ⟨C,_,hC,_⟩ := normalizationRealBlowup_exists_markedBoundaryCollars
  have hA (z : Z) : C.zeroSection z ∈ normalizationRealBlowupMinusExceptional := by
    rw [hC]
    exact normalizationRealBlowupOuterInclusion_retained z
  obtain ⟨D,hD,_⟩ := C.exists_transfer normalizationRealBlowupMinusExceptional hA
    (openOverlapGlueInl e) normalizationResolvedNullBordism_left_isLocalDiffeomorph
      (openOverlapGlueInl_isOpenEmbedding e).injective
  refine ⟨D,fun z => ?_⟩
  rw [hD]
  exact congrArg (openOverlapGlueInl e) (Subtype.ext (hC z))

end

end Uniruledness.AbelianCover
