import Uniruledness.AbelianCover.NormalizationRealBlowupFreeOverlap
import Uniruledness.AbelianCover.CompatiblePartialAtlasTopology

/-!
# The global topology of the resolved normalization cylinder
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology TopologicalSpace

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev B := ℝ × (U × U)
private abbrev H := RealNormalBlowupHalfSpace
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev X := NormalizationRealCylinderBlowup
private abbrev Q := NormalizationComplexCylinderOrbit

private abbrev Index := Option (F × Fin 4)

private def Model : Index → Type
  | none => O
  | some _ => H

local instance realBlowupModelTopology (i : Index) : TopologicalSpace (Model i) := by
  cases i with
  | none => exact inferInstanceAs (TopologicalSpace O)
  | some j => exact inferInstanceAs (TopologicalSpace H)

private def chart (i : Index) : PartialEquiv X (Model i) :=
  match i with
  | none => normalizationRealBlowupFreePartialChart
  | some (p, d) => normalizationRealBlowupPartialChart p d

private theorem freeToLocal_overlap (p : F) (i : Fin 4) :
    (normalizationRealBlowupFreePartialChart.symm.trans (normalizationRealBlowupPartialChart p i)).source =
      Sum.inl ⁻¹' normalizationRealBlowupChartSource p i := by
  ext y
  change (y ∈ (univ : Set O) ∧ Sum.inl y ∈ normalizationRealBlowupChartSource p i) ↔ _
  simp

/-- The actual blow-up charts, together with the existing free orbit
space, form a compatible partial atlas. -/
def normalizationRealBlowupCompatibleAtlas : CompatiblePartialAtlas X Model := by
  refine ⟨chart, ?_, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | inl y => exact ⟨none, mem_range_self y⟩
    | inr z =>
      obtain ⟨p, i, h⟩ := normalizationRealBlowupExceptional_cover z
      exact ⟨some (p, i), h⟩
  · intro i
    cases i with
    | none => exact isOpen_univ
    | some j => exact normalizationRealBlowupChartTarget_isOpen j.1 j.2
  · intro i j
    cases i with
    | none =>
      cases j with
      | none =>
        change IsOpen (normalizationRealBlowupFreePartialChart.symm.trans normalizationRealBlowupFreePartialChart).source
        have he : (normalizationRealBlowupFreePartialChart.symm.trans normalizationRealBlowupFreePartialChart).source = univ := by
          ext y
          change (y ∈ (univ : Set O) ∧ Sum.inl y ∈ range (Sum.inl : O → X)) ↔ _
          simp
        rw [he]
        exact isOpen_univ
      | some b =>
        change IsOpen (normalizationRealBlowupFreePartialChart.symm.trans (normalizationRealBlowupPartialChart b.1 b.2)).source
        rw [freeToLocal_overlap]
        exact normalizationRealBlowupFreeToPartialChart_overlap_isOpen b.1 b.2
    | some a =>
      cases j with
      | none => exact normalizationRealBlowupPartialToFree_overlap_isOpen a.1 a.2
      | some b => exact normalizationRealBlowupPartialChart_overlap_isOpen a.1 b.1 a.2 b.2
  · intro i j
    cases i with
    | none =>
      cases j with
      | none =>
        change ContinuousOn (fun y : O => normalizationRealBlowupFreePartialChart (Sum.inl y)) _
        exact continuous_id.continuousOn
      | some b =>
        change ContinuousOn (fun y : O => normalizationRealBlowupPartialChart b.1 b.2 (Sum.inl y))
          (normalizationRealBlowupFreePartialChart.symm.trans (normalizationRealBlowupPartialChart b.1 b.2)).source
        rw [freeToLocal_overlap]
        exact normalizationRealBlowupFreeToPartialChart_continuousOn b.1 b.2
    | some a =>
      cases j with
      | none => exact normalizationRealBlowupPartialToFree_continuousOn a.1 a.2
      | some b => exact normalizationRealBlowupPartialChart_change_continuousOn a.1 b.1 a.2 b.2

/-- The actual resolution receives its global topology from the
verified open and mutually continuous local coordinate changes. -/
instance normalizationRealBlowup_topologicalSpace : TopologicalSpace X :=
  normalizationRealBlowupCompatibleAtlas.toTopologicalSpace

/-- The original free orbit space is an open subset in the resolution. -/
def normalizationRealBlowupFreeChart : OpenPartialHomeomorph X O :=
  normalizationRealBlowupCompatibleAtlas.openPartialHomeomorph none

/-- Each original blow-up partial chart is now an actual
open partial homeomorphism of the global resolution. -/
def normalizationRealBlowupChart (p : F) (i : Fin 4) : OpenPartialHomeomorph X H :=
  normalizationRealBlowupCompatibleAtlas.openPartialHomeomorph (some (p, i))

theorem normalizationRealBlowupChart_toPartialEquiv (p : F) (i : Fin 4) :
    (normalizationRealBlowupChart p i).toPartialEquiv = normalizationRealBlowupPartialChart p i := rfl

theorem normalizationRealBlowupFreeChart_toPartialEquiv :
    normalizationRealBlowupFreeChart.toPartialEquiv = normalizationRealBlowupFreePartialChart := rfl

theorem normalizationRealBlowupFreeInclusion_openEmbedding :
    IsOpenEmbedding (Sum.inl : O → X) := by
  have h : normalizationRealBlowupFreeChart.target = (univ : Set O) := rfl
  have hEq : normalizationRealBlowupFreeChart.symm = (Sum.inl : O → X) := rfl
  have hOpen := normalizationRealBlowupFreeChart.symm.isOpenEmbedding (by rw [OpenPartialHomeomorph.symm_source, h])
  exact hOpen

/-- The blow-down map to the original compact Hausdorff orbit space
is continuous on the entire resolved space. -/
theorem normalizationRealBlowupDown_continuous : Continuous normalizationRealBlowupDown := by
  apply normalizationRealBlowupCompatibleAtlas.continuous_of_chartwise
  intro i
  cases i with
  | none =>
    change ContinuousOn (fun y : O => y.val) univ
    exact continuous_subtype_val.continuousOn
  | some a =>
    let p := a.1
    let j := a.2
    change ContinuousOn (normalizationRealBlowupDown ∘ (normalizationRealBlowupPartialChart p j).symm)
      (normalizationRealBlowupPartialChart p j).target
    have hRep : ContinuousOn (fun w : H => normalizationRealBlowupRepresentative p j w.val)
        (normalizationRealBlowupPartialChart p j).target :=
      (normalizationComplexCylinderReflectionChart p).symm.continuousOn.comp
        ((realNormalBlowupAmbientPoint_contDiff j).continuous.comp continuous_subtype_val).continuousOn
        (fun w hw => hw.2)
    apply (normalizationComplexCylinderOrbitProjection_continuous.comp_continuousOn hRep).congr
    intro w hw
    change normalizationRealBlowupDown ((normalizationRealBlowupPartialChart p j).symm w) = _
    rw [normalizationRealBlowupPartialChart_symm p j w hw, normalizationRealBlowupDown_param]
    rfl

end

end Uniruledness.AbelianCover
