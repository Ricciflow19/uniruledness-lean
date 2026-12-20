import Uniruledness.AbelianCover.NormalizationRealBlowupManifold
import Uniruledness.AbelianCover.HalfSpaceBoundaryAtlas

/-!
# The two genuine boundary components of the resolved cylinder
-/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev Z := normalizationComplexPoints
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev Y := NormalizationComplexCylinder
private abbrev X := NormalizationRealCylinderBlowup
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev orbitMap := normalizationComplexCylinderOrbitProjection

local instance realBlowupBoundaryCharts : ChartedSpace H X := normalizationRealBlowupChartedSpace
local instance realBlowupBoundarySmooth : IsManifold I ∞ X := normalizationRealBlowup_isManifold

private theorem boundaryPoint_iff_chart_zero (c : OpenPartialHomeomorph X H) (x : X)
    (hc : c ∈ atlas H X) (hx : x ∈ c.source) :
    I.IsBoundaryPoint x ↔ (I (c x)) 0 = 0 := by
  have h : I.IsInteriorPoint x ↔ 0 < (I (c x)) 0 := by
    rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc hx]
    have he : c.extend I x ∈ interior (c.extend I).target ↔ c.extend I x ∈ interior (range I) :=
      ⟨fun hz => c.interior_extend_target_subset_interior_range (I := I) hz,
        c.mem_interior_extend_target (c.map_source hx)⟩
    rw [he, interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint, h]
  exact ⟨fun hn => le_antisymm (le_of_not_gt hn) (c x).property, fun hz hn => (ne_of_gt hn) hz⟩

/-- Every projective normal direction introduced by the resolution
is a genuine smooth boundary point. -/
theorem normalizationRealBlowup_exceptional_isBoundaryPoint (z : N) :
    I.IsBoundaryPoint (Sum.inr z : X) := by
  obtain ⟨p, i, hSrc⟩ := normalizationRealBlowupExceptional_cover z
  let c := normalizationRealBlowupStandardChart p i
  have hc : c ∈ atlas H X := mem_range_self (Sum.inr (p, i))
  have hz : (Sum.inr z : X) ∈ c.source := (normalizationRealBlowupStandardChart_source p i).symm ▸ hSrc
  apply (boundaryPoint_iff_chart_zero c _ hc hz).mpr
  rw [normalizationRealBlowupStandardChart_radius,
    normalizationRealBlowupPartialChart_exceptional_apply p i z hSrc]

/-- On the free part the boundary consists precisely of the outer
time faces, which the involution identifies. -/
theorem normalizationRealBlowup_free_isBoundaryPoint_iff (y : O) (x : Y)
    (hy : y.val = orbitMap x) :
    I.IsBoundaryPoint (Sum.inl y : X) ↔ x.2.val = -1 ∨ x.2.val = 1 := by
  have hMem : orbitMap x ∈ normalizationComplexCylinderFreeOrbit := hy ▸ y.property
  have hFree := (normalizationComplexCylinderOrbitProjection_mem_free_iff x).mp hMem
  obtain ⟨A, hA⟩ := normalizationCylinderFreeSheet_exists x hFree
  have hSrc : x ∈ A.domain := hA ▸ A.center.property
  let c := A.blowupChart
  have hc : c ∈ atlas H X := mem_range_self (Sum.inl A)
  have hz : (Sum.inl y : X) ∈ c.source := (A.blowupChart_source_inl y).mpr ⟨x, hSrc, hy.symm⟩
  rw [boundaryPoint_iff_chart_zero c _ hc hz]
  change (I (A.blowupChart (Sum.inl y))) 0 = 0 ↔ _
  rw [A.blowupChart_apply x hSrc y hy, normalizationComplexCylinderHalfChart_apply, normalizationCylinderHalfSpaceLinearEquiv_first]
  have hT := ((normalizationComplexCylinderHalfChart_source A.base A.upper x).mp (A.subset_chart hSrc)).2
  cases hB : A.upper
  · simp [hB, normalizationCylinderInwardTime, normalizationCylinderTimeSlope] at hT ⊢
    constructor
    · intro h; exact Or.inl (by linarith)
    · rintro (h | h) <;> linarith
  · simp [hB, normalizationCylinderInwardTime, normalizationCylinderTimeSlope] at hT ⊢
    constructor
    · intro h; exact Or.inr (by linarith)
    · rintro (h | h) <;> linarith

/-- The positive outer time face, as a free point of the resolution. -/
def normalizationRealBlowupOuterInclusion (z : Z) : X :=
  Sum.inl ⟨normalizationComplexCylinderPositiveBoundary z,
    (normalizationComplexCylinderOrbitProjection_mem_free_iff (z, ⟨1, by norm_num⟩)).mpr
      (fun h => by
        have ht := (normalizationComplexCylinderReflection_fixed_iff (z, ⟨1, by norm_num⟩)).mp h
        norm_num at ht)⟩

theorem normalizationRealBlowupOuterInclusion_injective :
    Injective normalizationRealBlowupOuterInclusion := by
  intro x y h
  exact normalizationComplexCylinderPositiveBoundary_injective (congrArg Subtype.val (Sum.inl.inj h))

theorem normalizationRealBlowupOuterInclusion_isBoundaryPoint (z : Z) :
    I.IsBoundaryPoint (normalizationRealBlowupOuterInclusion z) :=
  (normalizationRealBlowup_free_isBoundaryPoint_iff _ (z, ⟨1, by norm_num⟩) rfl).mpr (Or.inr rfl)

/-- The full actual manifold boundary is the disjoint union of the
original normalization and its exceptional projective normal bundle. -/
theorem normalizationRealBlowup_boundary_eq :
    I.boundary X = range normalizationRealBlowupOuterInclusion ∪ range (Sum.inr : N → X) := by
  ext x
  constructor
  · intro hx
    cases x with
    | inr z => exact Or.inr ⟨z, rfl⟩
    | inl y =>
      obtain ⟨x, hxO⟩ := normalizationComplexCylinderOrbitProjection_surjective y.val
      rcases (normalizationRealBlowup_free_isBoundaryPoint_iff y x hxO.symm).mp hx with ht | ht
      · refine Or.inl ⟨normalizationComplexConjugation x.1, ?_⟩
        apply congrArg Sum.inl
        apply Subtype.ext
        change orbitMap (normalizationComplexConjugation x.1, ⟨1, by norm_num⟩) = y.val
        have hRep : (normalizationComplexConjugation x.1, ⟨1, by norm_num⟩) =
            normalizationComplexCylinderReflection x := Prod.ext rfl (Subtype.ext (by change (1 : ℝ) = -x.2.val; rw [ht]; norm_num))
        rw [hRep]
        exact (involutionOrbitMap_involution _ _ x).trans hxO
      · refine Or.inl ⟨x.1, ?_⟩
        apply congrArg Sum.inl
        apply Subtype.ext
        change orbitMap (x.1, ⟨1, by norm_num⟩) = y.val
        have hRep : (x.1, ⟨1, by norm_num⟩) = x := Prod.ext rfl (Subtype.ext ht.symm)
        rw [hRep]
        exact hxO
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact normalizationRealBlowupOuterInclusion_isBoundaryPoint z
    · exact normalizationRealBlowup_exceptional_isBoundaryPoint z

theorem normalizationRealBlowup_boundary_components_disjoint :
    Disjoint (range normalizationRealBlowupOuterInclusion) (range (Sum.inr : N → X)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, rfl⟩ ⟨n, hn⟩
  contradiction

end

end Uniruledness.AbelianCover
