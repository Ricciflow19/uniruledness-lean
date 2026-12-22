import Uniruledness.AbelianCover.RealIncidenceOneCollar
import Uniruledness.AbelianCover.CompactProductCollarGluing

/-!
# An actual compact smooth four-dimensional filling of the real fixed locus
-/

namespace Uniruledness.AbelianCover

open Set Filter Function Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev M := ↥normalizationRealIncidence
private abbrev W := ToricRealCylinderResolved
private abbrev R := ↥toricRealPoints
private abbrev F := ↥normalizationRealPoints
private abbrev H := EuclideanHalfSpace 4
private abbrev U := Fin 3 → ℝ
private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, U)
private abbrev K := J.prod (𝓡∂ 1)

local instance realFixedFillingToricT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance realFixedFillingRadicalT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) := complexProjectivization_t2Space (Fin 4)
local instance realFixedFillingMCharts : ChartedSpace H M := normalizationRealIncidenceChartedSpace
local instance realFixedFillingMManifold : IsManifold I ∞ M := normalizationRealIncidence_isManifold
local instance realFixedFillingWCharts : ChartedSpace H W := toricRealCylinderResolvedChartedSpace
local instance realFixedFillingWManifold : IsManifold I ∞ W := toricRealCylinderResolved_isManifold
local instance realFixedFillingWCompact : CompactSpace W := toricRealCylinderResolved_compactHausdorff.1
local instance realFixedFillingWT2 : T2Space W := toricRealCylinderResolved_compactHausdorff.2
local instance realFixedFillingRCharts : ChartedSpace U R := toricFixedRealChartedSpace
local instance realFixedFillingRManifold : IsManifold J ∞ R := toricFixedRealPoints_isManifold
local instance realFixedFillingToricCompact : CompactSpace R := by
  letI : CompactSpace toricComplexPoints :=
    normalizationComplexProjection_surjective.compactSpace normalizationComplexProjection_continuous
  exact isCompact_iff_compactSpace.mp toricRealPoints_isClosed.isCompact
local instance realFixedFillingToricNonempty : Nonempty R := ⟨toricRealVertexMap 7 0⟩

/-- Remove only the toric endpoint of the compact incidence bordism. -/
def normalizationRealIncidenceMinusToricBoundary : Opens M :=
  ⟨{p | 0 < normalizationRealIncidenceOneTime p}, isOpen_lt continuous_const normalizationRealIncidenceOneTime_continuous⟩

/-- The filling piece with its entire boundary removed. -/
def toricRealCylinderResolvedInterior : Opens W :=
  ⟨I.interior W, I.isOpen_interior (n := ∞) (by simp)⟩

private abbrev A := ↥normalizationRealIncidenceMinusToricBoundary
private abbrev B := ↥toricRealCylinderResolvedInterior

private theorem incidenceMinus_mem_iff {r : ℝ} (hr : 0 < r) {V : Opens M}
    (D : (R × realFillingCollarTime r) ≃ₘ^∞⟮K, I⟯ V)
    (hV : (V : Set M) = {p | normalizationRealIncidenceOneTime p < r})
    (hTime : ∀ p, normalizationRealIncidenceOneTime (D p).val = p.2.val.val 0)
    (x : M) :
    x ∈ normalizationRealIncidenceMinusToricBoundary ↔ x ∉ smoothHalfSpaceCollarStrip D {0} := by
  constructor
  · intro hx h
    obtain ⟨y, ⟨p, hp, rfl⟩, rfl⟩ := h
    have ht : 0 < normalizationRealIncidenceOneTime (D p).val := hx
    rw [hTime, mem_singleton_iff.mp hp] at ht
    exact (lt_irrefl _ ht)
  · intro hx
    change 0 < normalizationRealIncidenceOneTime x
    by_contra h
    have ht : normalizationRealIncidenceOneTime x = 0 :=
      le_antisymm (le_of_not_gt h) (by
        change 0 ≤ 2 * (1 - x.val.1.val)
        linarith [x.val.1.property.2])
    have hX : x ∈ V := by
      change x ∈ (V : Set M)
      rw [hV]
      change normalizationRealIncidenceOneTime x < r
      rw [ht]
      exact hr
    let p := D.symm ⟨x, hX⟩
    have he : (D p).val = x := congrArg Subtype.val (D.apply_symm_apply ⟨x, hX⟩)
    have hp : p.2.val.val 0 = 0 := (hTime p).symm.trans ((congrArg normalizationRealIncidenceOneTime he).trans ht)
    exact hx ⟨D p, ⟨p, hp, rfl⟩, he⟩

local instance realFixedFillingWBoundaryCharts : ChartedSpace U toricRealCylinderResolvedBoundary :=
  toricRealCylinderResolvedBoundaryChartedSpace

private theorem toricInterior_mem_iff (x : W) :
    x ∈ toricRealCylinderResolvedInterior ↔
      x ∉ smoothHalfSpaceCollarStrip toricRealCylinderResolvedProductCollar {0} := by
  constructor
  · intro hx h
    obtain ⟨y, ⟨p, hp, rfl⟩, rfl⟩ := h
    have he : p.2 = ⟨0, by change (0 : ℝ) < 1 / 2; norm_num⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      ext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      exact mem_singleton_iff.mp hp
    have hEq : p = (p.1, ⟨0, by change (0 : ℝ) < 1 / 2; norm_num⟩) := Prod.ext rfl he
    have hB : I.IsBoundaryPoint (toricRealCylinderResolvedProductCollar p).val := by
      rw [hEq, toricRealCylinderResolvedProductCollar_zero]
      exact (toricRealCylinderResolvedBoundaryDiffeomorph p.1).property
    exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).mp hB hx
  · intro hx
    change I.IsInteriorPoint x
    by_contra h
    have hB := (I.isBoundaryPoint_iff_not_isInteriorPoint x).mpr h
    let b : toricRealCylinderResolvedBoundary := ⟨x, hB⟩
    obtain ⟨y, hy⟩ := toricRealCylinderResolvedBoundaryDiffeomorph.surjective b
    let p : R × toricRealCylinderCollarTime := (y, ⟨0, by change (0 : ℝ) < 1 / 2; norm_num⟩)
    have he : (toricRealCylinderResolvedProductCollar p).val = x := by
      change (toricRealCylinderResolvedProductCollar (y, _)).val = x
      rw [toricRealCylinderResolvedProductCollar_zero]
      exact congrArg (Subtype.val : ↥toricRealCylinderResolvedBoundary → W) hy
    have hp : p.2.val.val 0 ∈ ({0} : Set ℝ) := by
      change (0 : ℝ) ∈ ({0} : Set ℝ)
      exact mem_singleton _
    exact hx ⟨toricRealCylinderResolvedProductCollar p, ⟨p, hp, rfl⟩, he⟩

set_option maxHeartbeats 18000000 in
/-- Reflecting the two toric collars gives a compact Hausdorff smooth
open gluing of the real incidence bordism and the explicit toric filling. -/
theorem normalizationRealFixedFillingOverlap_exists :
    ∃ e : OpenPartialHomeomorph A B,
      CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target := by
  obtain ⟨r, hr, hr₁, V, D, hV, hTime, _, _⟩ := normalizationRealIncidenceOne_exists_productCollar
  have hSafe₀ (x : HalfLine) (hx : x.val 0 ≤ r / 2) : x ∈ realFillingCollarTime r := by
    change x.val 0 < r
    linarith
  have hSafe₁ (x : HalfLine) (hx : x.val 0 ≤ r / 2) : x ∈ toricRealCylinderCollarTime := by
    change x.val 0 < (1 / 2 : ℝ)
    linarith
  exact exists_compact_productCollar_gluing D toricRealCylinderResolvedProductCollar
    (r / 2) (half_pos hr) hSafe₀ hSafe₁
    normalizationRealIncidenceMinusToricBoundary toricRealCylinderResolvedInterior
    (incidenceMinus_mem_iff hr D hV hTime) toricInterior_mem_iff

/-- A fixed choice of the verified compact smooth open gluing. -/
def normalizationRealFixedFillingOverlap : OpenPartialHomeomorph A B :=
  Classical.choose normalizationRealFixedFillingOverlap_exists

private theorem fillingOverlap_spec :
    CompactSpace (OpenOverlapGlue normalizationRealFixedFillingOverlap) ∧
      T2Space (OpenOverlapGlue normalizationRealFixedFillingOverlap) ∧
      ContMDiffOn I I ∞ normalizationRealFixedFillingOverlap normalizationRealFixedFillingOverlap.source ∧
      ContMDiffOn I I ∞ normalizationRealFixedFillingOverlap.symm normalizationRealFixedFillingOverlap.target :=
  Classical.choose_spec normalizationRealFixedFillingOverlap_exists

/-- The actual compact four-dimensional filling of the real fixed locus. -/
abbrev NormalizationRealFixedFilling := OpenOverlapGlue normalizationRealFixedFillingOverlap

theorem normalizationRealFixedFilling_compactHausdorff :
    CompactSpace NormalizationRealFixedFilling ∧ T2Space NormalizationRealFixedFilling :=
  ⟨fillingOverlap_spec.1, fillingOverlap_spec.2.1⟩

/-- Its smooth half-space atlas comes from the actual two smooth pieces. -/
@[instance_reducible]
def normalizationRealFixedFillingChartedSpace : ChartedSpace H NormalizationRealFixedFilling :=
  openOverlapChartedSpace (E := H) normalizationRealFixedFillingOverlap

theorem normalizationRealFixedFilling_isManifold :
    letI := normalizationRealFixedFillingChartedSpace
    IsManifold I ∞ NormalizationRealFixedFilling :=
  openOverlapGlue_isManifold_withCorners I normalizationRealFixedFillingOverlap
    fillingOverlap_spec.2.2.1 fillingOverlap_spec.2.2.2


private abbrev BdA := ↥(I.boundary A)
private abbrev BdM := ↥normalizationRealIncidenceBoundary
private abbrev Z0 := ↥normalizationRealIncidenceZeroBoundary

local instance realFixedFillingMBoundaryCharts : ChartedSpace U BdM :=
  normalizationRealIncidenceBoundaryChartedSpace
local instance realFixedFillingMBoundaryManifold : IsManifold J ∞ BdM :=
  linearBoundary_isManifold I (halfSpaceLinearBoundaryCoordinates 3)
local instance realFixedFillingABoundaryCharts : ChartedSpace U BdA :=
  linearBoundaryChartedSpace I (halfSpaceLinearBoundaryCoordinates 3)
local instance realFixedFillingABoundaryManifold : IsManifold J ∞ BdA :=
  linearBoundary_isManifold I (halfSpaceLinearBoundaryCoordinates 3)
local instance realFixedFillingFCharts : ChartedSpace U F := normalizationRealFixedChartedSpace
local instance realFixedFillingFManifold : IsManifold J ∞ F := normalizationRealFixedPoints_isManifold

/-- The part of the incidence manifold retained for the gluing has boundary
precisely at the original real normalization endpoint zero. -/
theorem normalizationRealIncidenceMinusToric_isBoundaryPoint_iff (x : A) :
    I.IsBoundaryPoint x ↔ x.val.val.1.val = 0 := by
  have hLocal := isLocalDiffeomorph_opensInclusion (I := I) normalizationRealIncidenceMinusToricBoundary x
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint, hLocal.isInteriorPoint_iff (by simp),
    ← I.isBoundaryPoint_iff_not_isInteriorPoint, normalizationRealIncidence_isBoundaryPoint_iff]
  constructor
  · rintro (h | h)
    · exact h
    · have ht : 0 < normalizationRealIncidenceOneTime x.val := x.property
      change 0 < 2 * (1 - x.val.val.1.val) at ht
      rw [h] at ht
      norm_num at ht
  · exact Or.inl

/-- The retained incidence boundary identifies with the open zero-endpoint
component of the original incidence boundary. -/
def retainedIncidenceBoundaryToZero (b : BdA) : Z0 := by
  have ht := (normalizationRealIncidenceMinusToric_isBoundaryPoint_iff b.val).mp b.property
  let q : BdM := ⟨b.val.val, (normalizationRealIncidence_isBoundaryPoint_iff _).mpr (Or.inl ht)⟩
  exact ⟨q, (normalizationRealIncidenceZeroBoundary_mem_iff q).mpr ht⟩

/-- Its inverse views the zero endpoint in the open retained incidence piece. -/
def zeroIncidenceBoundaryToRetained (b : Z0) : BdA := by
  have ht := (normalizationRealIncidenceZeroBoundary_mem_iff b.val).mp b.property
  let q : A := ⟨b.val.val, by change 0 < 2 * (1 - b.val.val.val.1.val); rw [ht]; norm_num⟩
  exact ⟨q, (normalizationRealIncidenceMinusToric_isBoundaryPoint_iff q).mpr ht⟩

theorem retainedIncidenceBoundaryToZero_contMDiff :
    ContMDiff J J ∞ retainedIncidenceBoundaryToZero := by
  apply (ContMDiff.subtypeVal_comp_iff normalizationRealIncidenceZeroBoundary _).mp
  apply (linearBoundary_contMDiff_into_iff I (halfSpaceLinearBoundaryCoordinates 3) J _).mpr
  exact contMDiff_subtype_val.comp (linearBoundary_contMDiff_inclusion I (halfSpaceLinearBoundaryCoordinates 3))

theorem zeroIncidenceBoundaryToRetained_contMDiff :
    ContMDiff J J ∞ zeroIncidenceBoundaryToRetained := by
  apply (linearBoundary_contMDiff_into_iff I (halfSpaceLinearBoundaryCoordinates 3) J _).mpr
  apply (ContMDiff.subtypeVal_comp_iff normalizationRealIncidenceMinusToricBoundary _).mp
  exact (linearBoundary_contMDiff_inclusion I (halfSpaceLinearBoundaryCoordinates 3)).comp contMDiff_subtype_val

/-- The actual retained boundary is smoothly the original zero component. -/
def retainedIncidenceBoundaryDiffeomorph : BdA ≃ₘ^∞⟮J, J⟯ Z0 where
  toFun := retainedIncidenceBoundaryToZero
  invFun := zeroIncidenceBoundaryToRetained
  left_inv := fun b => Subtype.ext (Subtype.ext rfl)
  right_inv := fun b => Subtype.ext (Subtype.ext rfl)
  contMDiff_toFun := retainedIncidenceBoundaryToZero_contMDiff
  contMDiff_invFun := zeroIncidenceBoundaryToRetained_contMDiff

local instance realFixedFillingGluedCharts : ChartedSpace H NormalizationRealFixedFilling :=
  normalizationRealFixedFillingChartedSpace
local instance realFixedFillingGluedManifold : IsManifold I ∞ NormalizationRealFixedFilling :=
  normalizationRealFixedFilling_isManifold

/-- The genuine boundary of the compact smooth real fixed-locus filling. -/
abbrev normalizationRealFixedFillingBoundary := I.boundary NormalizationRealFixedFilling

/-- Its induced three-dimensional smooth boundary atlas. -/
@[instance_reducible]
def normalizationRealFixedFillingBoundaryChartedSpace :
    ChartedSpace U normalizationRealFixedFillingBoundary :=
  linearBoundaryChartedSpace I (halfSpaceLinearBoundaryCoordinates 3)

local instance realFixedFillingBoundaryCharts : ChartedSpace U normalizationRealFixedFillingBoundary :=
  normalizationRealFixedFillingBoundaryChartedSpace

/-- The genuine entire boundary is smoothly diffeomorphic to precisely
the original real fixed locus of complex conjugation. -/
def normalizationRealFixedFillingBoundaryDiffeomorph :
    F ≃ₘ^∞⟮J, J⟯ normalizationRealFixedFillingBoundary := by
  have hB (y : B) : I.IsInteriorPoint y :=
    I.isInteriorPoint_iff_isInteriorPoint_val.mpr y.property
  let D := Classical.choose (exists_openOverlapGlue_boundaryDiffeomorph_of_interiorRight I
    (halfSpaceLinearBoundaryCoordinates 3) normalizationRealFixedFillingOverlap
      fillingOverlap_spec.2.2.1 fillingOverlap_spec.2.2.2 hB)
  exact (normalizationRealIncidenceZeroBoundaryDiffeomorph.trans retainedIncidenceBoundaryDiffeomorph.symm).trans D


/-- The fixed-locus boundary identification is the original incidence
zero inclusion followed by the inclusion of the retained left piece. -/
theorem normalizationRealFixedFillingBoundaryDiffeomorph_apply (p : F) :
    (normalizationRealFixedFillingBoundaryDiffeomorph p).val =
      openOverlapGlueInl normalizationRealFixedFillingOverlap
        (zeroIncidenceBoundaryToRetained (normalizationRealIncidenceZeroBoundaryDiffeomorph p)).val := by
  have hB (y : B) : I.IsInteriorPoint y :=
    I.isInteriorPoint_iff_isInteriorPoint_val.mpr y.property
  let h := exists_openOverlapGlue_boundaryDiffeomorph_of_interiorRight I
    (halfSpaceLinearBoundaryCoordinates 3) normalizationRealFixedFillingOverlap
      fillingOverlap_spec.2.2.1 fillingOverlap_spec.2.2.2 hB
  exact Classical.choose_spec h _

/-- Inclusion of the retained real incidence piece into the actual
four-dimensional filling is an injective local diffeomorphism. -/
theorem normalizationRealFixedFilling_left_isLocalDiffeomorph :
    IsLocalDiffeomorph I I ∞ (openOverlapGlueInl normalizationRealFixedFillingOverlap) :=
  isLocalDiffeomorph_of_lifted_charts_withCorners I
    (openOverlapGlueInl_isOpenEmbedding normalizationRealFixedFillingOverlap)
    (fun c hc => Or.inl ⟨c,hc,rfl⟩)

/-- The compact smooth filling is second countable, as required for
smooth partitions of unity and the tangent bundle constructions. -/
theorem normalizationRealFixedFilling_secondCountable :
    SecondCountableTopology NormalizationRealFixedFilling := by
  letI : CompactSpace NormalizationRealFixedFilling := normalizationRealFixedFilling_compactHausdorff.1
  letI : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H NormalizationRealFixedFilling

/-- The induced boundary charts form the expected smooth three-dimensional manifold. -/
theorem normalizationRealFixedFillingBoundary_isManifold :
    IsManifold J ∞ normalizationRealFixedFillingBoundary :=
  linearBoundary_isManifold I (halfSpaceLinearBoundaryCoordinates 3)

end

end Uniruledness.AbelianCover
