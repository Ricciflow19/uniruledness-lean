import Uniruledness.AbelianCover.NormalizationCylinderOrientedTransitions
import Uniruledness.AbelianCover.RestrictedQuotientChartTransitions

/-!
# Free-sheet manifold charts of the actual resolved cylinder
-/

namespace Uniruledness.AbelianCover

open Set Function Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev Y := NormalizationComplexCylinder
private abbrev X := NormalizationRealCylinderBlowup
private abbrev Q := NormalizationComplexCylinderOrbit
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev σ := normalizationComplexCylinderReflection
private abbrev orbitMap := normalizationComplexCylinderOrbitProjection
private abbrev hσ := normalizationComplexCylinderReflection_involutive
private abbrev hCont := normalizationComplexCylinderReflection_continuous

local instance realBlowupFreeChartToricT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) :=
  complexProjectivization_t2Space ToricHomogeneousIndex
local instance realBlowupFreeChartBranchT2 : T2Space (ℙ ℂ (Fin 4 → ℂ)) :=
  complexProjectivization_t2Space (Fin 4)

/-- A free sheet in one of the actual oriented cylinder charts. -/
structure NormalizationCylinderFreeSheet where
  base : NormalizationComplexAnalyticChart
  upper : Bool
  domain : Opens Y
  subset_chart : (domain : Set Y) ⊆ (normalizationComplexCylinderHalfChart base upper).source
  disjoint : Disjoint (domain : Set Y) (σ ⁻¹' (domain : Set Y))
  center : domain

/-- Such a sheet exists at every nonfixed cylinder point. -/
theorem normalizationCylinderFreeSheet_exists (x : Y) (hFree : σ x ≠ x) :
    ∃ A : NormalizationCylinderFreeSheet, A.center.val = x := by
  obtain ⟨S, hS, hx, hD⟩ := involution_exists_disjoint_open σ hCont x hFree
  obtain ⟨A, a, ha⟩ := normalizationComplexCylinderHalfChart_cover x
  let c := normalizationComplexCylinderHalfChart A a
  let U : Opens Y := ⟨S ∩ c.source, hS.inter c.open_source⟩
  exact ⟨⟨A, a, U, inter_subset_right, hD.mono inter_subset_left (preimage_mono inter_subset_left), ⟨x, hx, ha⟩⟩, rfl⟩

namespace NormalizationCylinderFreeSheet

variable (A : NormalizationCylinderFreeSheet)

private abbrev c := normalizationComplexCylinderHalfChart A.base A.upper

theorem free {x : Y} (hx : x ∈ A.domain) : σ x ≠ x :=
  fun h => Set.disjoint_left.mp A.disjoint hx (show σ x ∈ A.domain from h.symm ▸ hx)

/-- The ordinary chart coordinates identify precisely the orbits in
the disjoint free sheet and are open there. -/
def coordinateData : InvolutionOrbitCoordinateData (V := H) σ hσ := by
  let f (x : A.domain) := c A x.val
  have hF : Continuous f := continuousOn_univ.mp ((c A).continuousOn.comp continuous_subtype_val.continuousOn
    (fun x _ => A.subset_chart x.property))
  refine ⟨A.domain, f, hF, ?_, ?_⟩
  · intro S hS
    have hOpen := A.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap S hS
    have hSub : (Subtype.val : A.domain → Y) '' S ⊆ (c A).source := by
      rintro _ ⟨x, _, rfl⟩
      exact A.subset_chart x.property
    have he : f '' S = (c A) '' ((Subtype.val : A.domain → Y) '' S) := by rw [image_image]
    rw [he]
    exact (c A).isOpen_image_of_subset_source hOpen hSub
  · intro x y
    constructor
    · intro h
      exact congrArg orbitMap ((c A).injOn (A.subset_chart x.property) (A.subset_chart y.property) h)
    · intro h
      rcases (involutionOrbitMap_eq_iff σ hσ x.val y.val).mp h with he | he
      · exact congrArg (c A) he.symm
      · have hMem : σ x.val ∈ A.domain := he ▸ y.property
        exact (Set.disjoint_left.mp A.disjoint x.property hMem).elim

/-- The chart induced on the orbit space by the actual sheet. -/
def orbitChart : OpenPartialHomeomorph Q H :=
  A.coordinateData.chart σ hσ hCont A.center

theorem orbitChart_source : A.orbitChart.source = orbitMap '' A.domain :=
  A.coordinateData.chart_source σ hσ hCont A.center

theorem orbitChart_apply (x : Y) (hx : x ∈ A.domain) :
    A.orbitChart (orbitMap x) = c A x :=
  A.coordinateData.chart_apply σ hσ hCont A.center ⟨x, hx⟩

theorem orbitChart_inverse (w : H) (hw : w ∈ A.orbitChart.target) :
    w ∈ (c A).target ∧ (c A).symm w ∈ A.domain ∧
      A.orbitChart.symm w = orbitMap ((c A).symm w) := by
  have hT : w ∈ range (fun x : A.domain => c A x.val) :=
    A.coordinateData.chart_target σ hσ hCont A.center ▸ hw
  obtain ⟨x, hx⟩ := hT
  have hSrc := A.subset_chart x.property
  have hW : w ∈ (c A).target := hx ▸ (c A).map_source hSrc
  have hBack : (c A).symm w = x.val := by rw [← hx, (c A).left_inv hSrc]
  refine ⟨hW, hBack.symm ▸ x.property, ?_⟩
  have hO : orbitMap x.val ∈ A.orbitChart.source := by
    rw [orbitChart_source]
    exact ⟨x.val, x.property, rfl⟩
  have hApply : A.orbitChart (orbitMap x.val) = w :=
    (A.orbitChart_apply x.val x.property).trans hx
  rw [hBack, ← hApply, A.orbitChart.left_inv hO]

/-- The corresponding chart on the actual free orbit subtype. -/
def freeChart : OpenPartialHomeomorph O H :=
  restrictedQuotientChart normalizationComplexCylinderFreeOrbit normalizationComplexCylinderFreeOrbit_nonempty A.orbitChart ⊤

/-- The actual open free-sheet chart of the globally resolved space. -/
def blowupChart : OpenPartialHomeomorph X H :=
  normalizationRealBlowupFreeChart.trans A.freeChart

theorem blowupChart_source_inl (y : O) :
    (Sum.inl y : X) ∈ A.blowupChart.source ↔ y.val ∈ orbitMap '' A.domain := by
  change ((Sum.inl y : X) ∈ range (Sum.inl : O → X) ∧ y ∈ A.freeChart.source) ↔ _
  rw [show A.freeChart.source = Subtype.val ⁻¹' (A.orbitChart.source ∩ (⊤ : Opens Q)) from
    restrictedQuotientChart_source _ _ _ _, A.orbitChart_source]
  simp

theorem blowupChart_apply (x : Y) (hx : x ∈ A.domain) (y : O) (hy : y.val = orbitMap x) :
    A.blowupChart (Sum.inl y) = c A x := by
  change A.freeChart y = _
  change A.orbitChart y.val = _
  rw [hy]
  exact A.orbitChart_apply x hx

theorem blowupChart_inverse (w : H) (hw : w ∈ A.blowupChart.target) :
    w ∈ (c A).target ∧ (c A).symm w ∈ A.domain ∧
      ∃ y : O, A.blowupChart.symm w = Sum.inl y ∧ y.val = orbitMap ((c A).symm w) := by
  have hT : w ∈ A.freeChart.target := hw.1
  have hO := restrictedQuotientChart_inverse normalizationComplexCylinderFreeOrbit
    normalizationComplexCylinderFreeOrbit_nonempty A.orbitChart ⊤ w hT
  have h := A.orbitChart_inverse w hO.1
  exact ⟨h.1, h.2.1, A.freeChart.symm w, rfl, hO.2.trans h.2.2⟩

end NormalizationCylinderFreeSheet

/-- Every point of the free part of the resolution is in a genuine
ordinary cylinder sheet chart. -/
theorem normalizationRealBlowupFreeChart_cover (y : O) :
    ∃ A : NormalizationCylinderFreeSheet, (Sum.inl y : X) ∈ A.blowupChart.source := by
  obtain ⟨x, hx⟩ := normalizationComplexCylinderOrbitProjection_surjective y.val
  have hFree : σ x ≠ x :=
    (normalizationComplexCylinderOrbitProjection_mem_free_iff x).mp (hx.symm ▸ y.property)
  obtain ⟨A, hA⟩ := normalizationCylinderFreeSheet_exists x hFree
  exact ⟨A, (A.blowupChart_source_inl y).mpr ⟨x, hA ▸ A.center.property, hx⟩⟩

end

end Uniruledness.AbelianCover
