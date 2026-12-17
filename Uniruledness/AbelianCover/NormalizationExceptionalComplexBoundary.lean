import Uniruledness.AbelianCover.NormalizationExceptionalSheetSupport
import Uniruledness.AbelianCover.ToricRayZeroComplexCharts

/-!
# Disjoint complex boundary sheets and their tangential coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization Manifold

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ
local instance (I : Type) [Fintype I] : T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev G := ULift CoverCharacter
private abbrev V := Fin 3 → ℂ

/-- The complex points of the entire exceptional preimage. -/
abbrev normalizationExceptionalComplexBoundary :=
  {q : M // p (normalizationComplexPointSupport q) ∈ rayBoundarySet ℂ 0}

/-- The exceptional preimage is homeomorphic to the disjoint union of
its complex sheets. -/
def NormalizationExceptionalDivisorAtlas.exceptionalComplexBoundaryHomeomorph
    (R : NormalizationExceptionalDivisorAtlas) :
    (Σ a : G, normalizationExceptionalSheetComplexPoints (R.sheet a)) ≃ₜ
      normalizationExceptionalComplexBoundary := by
  let f (q : Σ a : G, normalizationExceptionalSheetComplexPoints (R.sheet a)) :
      normalizationExceptionalComplexBoundary :=
    ⟨q.2.val, (R.projection_mem_rayZero_iff_exists_sheet _).mpr ⟨q.1, q.2.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, q⟩ ⟨b, r⟩ h
      have hPoint : q.val = r.val := congrArg Subtype.val h
      have hab : a = b := by
        by_contra hne
        exact (Set.disjoint_left.mp (R.disjointSupport hne)) q.property (hPoint.symm ▸ r.property)
      subst b
      exact congrArg (Sigma.mk a) (Subtype.ext hPoint)
    · intro q
      obtain ⟨a, ha⟩ := (R.projection_mem_rayZero_iff_exists_sheet _).mp q.property
      exact ⟨⟨a, ⟨q.val, ha⟩⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective f hf
  have hCont : Continuous e := by
    apply continuous_sigma
    intro a
    exact continuous_subtype_val.subtype_mk _
  exact hCont.homeoOfEquivCompactToT2

/-- The complex boundary is compact, because it is homeomorphic to
any of its compact exceptional sheets. -/
theorem toricRayZeroComplexPoints_compactSpace : CompactSpace toricRayZeroComplexPoints := by
  let R := Classical.choice normalizationExceptionalDivisorAtlas_nonempty
  let a : G := 0
  letI : IsClosedImmersion (R.sheet a) := R.closed a
  let e := normalizationExceptionalSheetComplexHomeomorph (R.sheet a) (R.overBoundary a)
  exact e.surjective.compactSpace e.continuous

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The covering projection on a sheet reads exactly the tangential
coordinates of an unramified normal chart. -/
theorem normalizationExceptionalSheet_tangentCoordinates
    (s : rayBoundary ℂ 0 ⟶ Z) [IsClosedImmersion s] (hs : s ≫ p = rayBoundaryInclusion ℂ 0)
    (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0) (A : NormalizationComplexAnalyticChart)
    (hA : ∀ y ∈ A.chart.target, normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap i y)
    (q : normalizationExceptionalSheetComplexPoints s) (hq : q.val ∈ A.chart.source) :
    let e := normalizationExceptionalSheetComplexHomeomorph s hs
    e q ∈ (toricRayZeroTangentChart i k hk).source ∧
    toricRayZeroTangentChart i k hk (e q) = (rayZeroNormalProductEquiv k (A.chart q.val)).1 := by
  let e := normalizationExceptionalSheetComplexHomeomorph s hs
  let y := A.chart q.val
  have hP : normalizationComplexProjection q.val = toricComplexVertexMap i y := by
    have h := hA y (A.chart.map_source hq)
    rwa [A.chart.left_inv hq] at h
  have hSrc : e q ∈ (toricRayZeroTangentChart i k hk).source := by
    rw [toricRayZeroTangentChart_source, toricComplexVertexChart_source]
    exact ⟨y, hP.symm⟩
  refine ⟨hSrc, ?_⟩
  rw [toricRayZeroTangentChart_apply _ _ _ _ hSrc,
    normalizationExceptionalSheetComplexHomeomorph_apply_val, hP, toricComplexVertexChart_apply_vertexMap]

end

end Uniruledness.AbelianCover
