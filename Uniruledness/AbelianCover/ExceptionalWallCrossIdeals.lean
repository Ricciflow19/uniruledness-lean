import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Uniruledness.AbelianCover.ExceptionalWallCurveLifts

/-!
# Exceptional sheet ideals on the other lifted wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A morphism disjoint from a closed immersion pulls back its defining
ideal to the unit ideal. -/
theorem closedImmersion_ker_comap_eq_top_of_disjoint {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsClosedImmersion g]
    (h : Disjoint (Set.range f) (Set.range g)) : g.ker.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  apply Closeds.ext
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  simp only [Closeds.coe_preimage, Set.mem_preimage, Closeds.coe_bot, Set.mem_empty_iff_false,
    iff_false, Scheme.Hom.support_ker, g.isClosedEmbedding.isClosed_range.closure_eq]
  exact Set.disjoint_left.mp h ⟨x, rfl⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalCrossBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ideal of an exceptional sheet becomes the unit ideal on the wall
curve lifted into any different sheet. -/
theorem hBranchNormalization_exceptionalWallCrossIdeals {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z)),
      (∀ g, IsClosedImmersion (s g)) ∧
      (∀ g, IsClosedImmersion (c g)) ∧
      (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      ∀ g h, g ≠ h → (s h).ker.comap (c g) = ⊤ := by
  obtain ⟨s, hClosed, hBase, hDisjoint⟩ := hBranchNormalization_boundaryClosedSheets K hζ hω
  have hRay : (0 : Fin 6) ∈ wallRays (0 : WallIndex) := by decide
  let j := wallCurveRayBoundaryMap K 0 0 hRay
  letI : IsClosedImmersion j := wallCurveRayBoundaryMap_isClosedImmersion K 0 0 hRay
  let c (g : ULift.{u} CoverCharacter) := j ≫ s g
  refine ⟨s, c, hClosed, ?_, ?_, ?_⟩
  · intro g
    letI := hClosed g
    exact inferInstanceAs (IsClosedImmersion (j ≫ s g))
  · intro g
    change (j ≫ s g) ≫ _ = _
    rw [Category.assoc, hBase g]
    exact wallCurveRayBoundaryMap_comp K 0 0 hRay
  · intro g h hgh
    letI := hClosed h
    apply closedImmersion_ker_comap_eq_top_of_disjoint (c g) (s h)
    apply (hDisjoint hgh).mono_left
    rintro _ ⟨x, rfl⟩
    exact ⟨j x, rfl⟩

end Uniruledness.AbelianCover
