import Uniruledness.AbelianCover.ClosedImmersionReducedLift
import Uniruledness.AbelianCover.NormalizationRayZeroProductCoordinates

/-!
# Complex points of an exceptional sheet and the toric boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev S := toricScheme ℂ
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev K := Spec (CommRingCat.of ℂ)
private abbrev T := toricComplexPoints
private abbrev M := normalizationComplexPoints
private abbrev B := rayBoundary ℂ 0
private abbrev b := rayBoundaryInclusion ℂ 0
private abbrev t := toricProjectiveEmbedding ℂ

local instance : IsClosedImmersion t := toricProjectiveEmbedding_isClosedImmersion ℂ
local instance : IsClosedImmersion b := rayBoundaryInclusion_isClosedImmersion ℂ 0
local instance (I : Type) [Fintype I] : T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I

/-- The morphism associated to a complex point of the toric base. -/
def toricComplexPointMorphism (q : T) : K ⟶ S := q.property.choose

theorem toricComplexPointMorphism_comp (q : T) :
    toricComplexPointMorphism q ≫ t = complexProjectiveSchemePoint ToricHomogeneousIndex q.val :=
  q.property.choose_spec

/-- The toric point morphism agrees with affine evaluation in a vertex chart. -/
theorem toricComplexPointMorphism_vertex (i : MaximalChart) (z : Fin 3 → ℂ) :
    toricComplexPointMorphism (toricComplexVertexMap i z) = complexAffinePoint z ≫ hBranchPolynomialChart ℂ i :=
  (cancel_mono t).mp ((toricComplexPointMorphism_comp _).trans (toricComplexVertexMap_schemePoint i z).symm)

/-- The algebraic support of a point in the ordinary complex toric space. -/
def toricComplexPointSupport (q : T) : S := toricComplexPointMorphism q (IsLocalRing.closedPoint ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationProjection_pointMorphism (q : M) :
    (normalizationComplexPointEquiv.symm q).val ≫ p = toricComplexPointMorphism (normalizationComplexProjection q) := by
  obtain ⟨i, z, hz⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1
    (normalizationComplexProjection q)
  have hZ : toricComplexVertexMap i z = normalizationComplexProjection q := hz
  calc
    (normalizationComplexPointEquiv.symm q).val ≫ p = complexAffinePoint z ≫ hBranchPolynomialChart ℂ i :=
      normalizationComplexPoint_projectionMorphism_in_vertex q i z hZ.symm
    _ = toricComplexPointMorphism (toricComplexVertexMap i z) := (toricComplexPointMorphism_vertex i z).symm
    _ = toricComplexPointMorphism (normalizationComplexProjection q) := congrArg toricComplexPointMorphism hZ

/-- Projection of algebraic support coincides with the support of the
ordinary complex projection. -/
theorem toricComplexPointSupport_normalizationProjection (q : M) :
    toricComplexPointSupport (normalizationComplexProjection q) = p (normalizationComplexPointSupport q) :=
  congrArg (fun u : K ⟶ S => u (IsLocalRing.closedPoint ℂ)) (normalizationProjection_pointMorphism q).symm

/-- The points of the closed toric boundary inside the complex projective toric space. -/
abbrev toricRayZeroComplexPoints := {q : T // toricComplexPointSupport q ∈ rayBoundarySet ℂ 0}

/-- The points of one actual exceptional sheet in the normalization. -/
abbrev normalizationExceptionalSheetComplexPoints (s : B ⟶ Z) :=
  {q : M // normalizationComplexPointSupport q ∈ s.ker.support}

private theorem point_morphism_lifts_of_mem_range {Y Z' : Scheme.{0}} (f : Y ⟶ Z')
    [IsClosedImmersion f] (x : K ⟶ Z') (hx : x (IsLocalRing.closedPoint ℂ) ∈ range f) :
    ∃ y : K ⟶ Y, y ≫ f = x := by
  letI : QuasiCompact x := quasiCompact_iff_forall_isAffineOpen.mpr fun U _ =>
    (Set.toFinite (x ⁻¹ᵁ U : Set K)).isCompact
  apply closedImmersion_exists_lift_of_range_subset f x
  rintro _ ⟨w, rfl⟩
  have hw : w = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rwa [hw]

private theorem sheetSupport_eq_range (s : B ⟶ Z) [IsClosedImmersion s] :
    (s.ker.support : Set Z) = range s := by
  rw [Scheme.Hom.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq]

private theorem exceptionalSheet_projection_mem_ray (s : B ⟶ Z) [IsClosedImmersion s]
    (hs : s ≫ p = b) (q : normalizationExceptionalSheetComplexPoints s) :
    toricComplexPointSupport (normalizationComplexProjection q.val) ∈ rayBoundarySet ℂ 0 := by
  obtain ⟨u, hu⟩ : normalizationComplexPointSupport q.val ∈ range s :=
    (sheetSupport_eq_range s) ▸ q.property
  unfold toricComplexPointSupport
  rw [← normalizationProjection_pointMorphism, ← rayBoundaryInclusion_range ℂ 0]
  exact ⟨u, (congrArg (fun j : B ⟶ S => j u) hs).symm.trans (congrArg p hu)⟩

private def exceptionalSheetProjection (s : B ⟶ Z) [IsClosedImmersion s] (hs : s ≫ p = b)
    (q : normalizationExceptionalSheetComplexPoints s) : toricRayZeroComplexPoints :=
  ⟨normalizationComplexProjection q.val, exceptionalSheet_projection_mem_ray s hs q⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalSheetProjection_injective (s : B ⟶ Z) [IsClosedImmersion s]
    (hs : s ≫ p = b) : Function.Injective (exceptionalSheetProjection s hs) := by
  intro q₁ q₂ h
  let x₁ := (normalizationComplexPointEquiv.symm q₁.val).val
  let x₂ := (normalizationComplexPointEquiv.symm q₂.val).val
  have hP : x₁ ≫ p = x₂ ≫ p := by
    change (normalizationComplexPointEquiv.symm q₁.val).val ≫ p = (normalizationComplexPointEquiv.symm q₂.val).val ≫ p
    rw [normalizationProjection_pointMorphism, normalizationProjection_pointMorphism]
    have hh : normalizationComplexProjection q₁.val = normalizationComplexProjection q₂.val :=
      congrArg (fun q : toricRayZeroComplexPoints => q.val) h
    rw [hh]
  obtain ⟨u₁, hu₁⟩ := point_morphism_lifts_of_mem_range s x₁ ((sheetSupport_eq_range s) ▸ q₁.property)
  obtain ⟨u₂, hu₂⟩ := point_morphism_lifts_of_mem_range s x₂ ((sheetSupport_eq_range s) ▸ q₂.property)
  have hu : u₁ = u₂ := by
    apply (cancel_mono b).mp
    rw [← hs, ← Category.assoc, ← Category.assoc, hu₁, hu₂, hP]
  have hx : x₁ = x₂ := by
    calc
      x₁ = u₁ ≫ s := hu₁.symm
      _ = u₂ ≫ s := congrArg (fun u => u ≫ s) hu
      _ = x₂ := hu₂
  exact Subtype.ext (normalizationComplexPointEquiv.symm.injective (Subtype.ext hx))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalSheetProjection_surjective (s : B ⟶ Z) [IsClosedImmersion s]
    (hs : s ≫ p = b) : Function.Surjective (exceptionalSheetProjection s hs) := by
  intro q
  let x := toricComplexPointMorphism q.val
  have hQ : x (IsLocalRing.closedPoint ℂ) ∈ range b := by
    rw [rayBoundaryInclusion_range ℂ 0]
    exact q.property
  obtain ⟨u, hu⟩ := point_morphism_lifts_of_mem_range b x hQ
  let y := u ≫ s
  have hyP : y ≫ p = x := by
    change (u ≫ s) ≫ p = x
    rw [Category.assoc, hs, hu]
  have hxGround : x ≫ toricStructureMap ℂ = 𝟙 K := by
    change toricComplexPointMorphism q.val ≫ toricStructureMap ℂ = _
    rw [← toricProjectiveEmbedding_comp_structureMap ℂ, ← Category.assoc, toricComplexPointMorphism_comp]
    have hGround : complexProjectiveSchemePoint ToricHomogeneousIndex q.val.val ≫
        polynomialProjectiveStructureMap ToricHomogeneousIndex ℂ = 𝟙 K := by
      unfold complexProjectiveSchemePoint
      rw [polynomialProjectivePoint_comp_structureMap]
      simp
    exact hGround
  have hyGround : y ≫ (p ≫ toricStructureMap ℂ) = 𝟙 K := by
    rw [← Category.assoc, hyP]
    exact hxGround
  let m := normalizationComplexPointEquiv ⟨y, hyGround⟩
  have hm : (normalizationComplexPointEquiv.symm m).val = y :=
    congrArg Subtype.val (normalizationComplexPointEquiv.symm_apply_apply ⟨y, hyGround⟩)
  have hMem : normalizationComplexPointSupport m ∈ s.ker.support := by
    change normalizationComplexPointSupport m ∈ (s.ker.support : Set Z)
    rw [sheetSupport_eq_range, normalizationComplexPointSupport, hm]
    exact ⟨u (IsLocalRing.closedPoint ℂ), rfl⟩
  refine ⟨⟨m, hMem⟩, Subtype.ext ?_⟩
  have hBase : toricComplexPointMorphism (normalizationComplexProjection m) =
      toricComplexPointMorphism q.val := by
    rw [← normalizationProjection_pointMorphism, hm, hyP]
  have hProj := congrArg (fun j : K ⟶ S => j ≫ t) hBase
  rw [toricComplexPointMorphism_comp, toricComplexPointMorphism_comp] at hProj
  exact Subtype.ext ((complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective (Subtype.ext hProj))

/-- The exceptional complex point set is compact as a closed subset
of the projective normalization. -/
instance normalizationExceptionalSheetComplexPoints_compact (s : B ⟶ Z) :
    CompactSpace (normalizationExceptionalSheetComplexPoints s) :=
  isCompact_iff_compactSpace.mp (s.ker.support.isClosed.preimage normalizationComplexPointSupport_continuous).isCompact

/-- Each actual exceptional sheet is identified homeomorphically with
the complex points of the ray-zero toric boundary by the covering map. -/
def normalizationExceptionalSheetComplexHomeomorph (s : B ⟶ Z) [IsClosedImmersion s]
    (hs : s ≫ p = b) : normalizationExceptionalSheetComplexPoints s ≃ₜ toricRayZeroComplexPoints := by
  let e := Equiv.ofBijective (exceptionalSheetProjection s hs)
    ⟨exceptionalSheetProjection_injective s hs, exceptionalSheetProjection_surjective s hs⟩
  have hCont : Continuous e :=
    (normalizationComplexProjection_continuous.comp continuous_subtype_val).subtype_mk _
  exact hCont.homeoOfEquivCompactToT2

@[simp]
theorem normalizationExceptionalSheetComplexHomeomorph_apply_val (s : B ⟶ Z) [IsClosedImmersion s]
    (hs : s ≫ p = b) (q : normalizationExceptionalSheetComplexPoints s) :
    (normalizationExceptionalSheetComplexHomeomorph s hs q).val =
      normalizationComplexProjection q.val :=
  rfl

end

end Uniruledness.AbelianCover
