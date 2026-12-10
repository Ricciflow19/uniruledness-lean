import Uniruledness.AbelianCover.ExplicitBoundaryClosedSheets
import Uniruledness.AppendixA.WallCurves

/-!
# The wall curve inside each closed exceptional sheet
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K]

private theorem wallCurveRayBoundary_kernel (w : WallIndex) (a : Fin 6) (ha : a ∈ wallRays w) :
    (rayBoundaryInclusion K a).ker ≤ (wallCurveInclusion K w).ker := by
  let I := rayBoundaryIdeal K a
  let J := Scheme.IdealSheafData.vanishingIdeal (wallCurveSupport K w)
  have h : I ≤ J := by
    apply Scheme.IdealSheafData.vanishingIdeal_antimono
    intro x hx
    exact hx a ha
  calc
    (rayBoundaryInclusion K a).ker = I := Scheme.IdealSheafData.ker_subschemeι I
    _ ≤ J := h
    _ = (wallCurveInclusion K w).ker := (Scheme.IdealSheafData.ker_subschemeι J).symm

local instance (a : Fin 6) : IsClosedImmersion (rayBoundaryInclusion K a) :=
  rayBoundaryInclusion_isClosedImmersion K a

/-- The wall curve factors through either of its two ray boundaries. -/
def wallCurveRayBoundaryMap (w : WallIndex) (a : Fin 6) (ha : a ∈ wallRays w) :
    wallCurve K w ⟶ rayBoundary K a :=
  IsClosedImmersion.lift (rayBoundaryInclusion K a) (wallCurveInclusion K w)
    (wallCurveRayBoundary_kernel K w a ha)

theorem wallCurveRayBoundaryMap_comp (w : WallIndex) (a : Fin 6) (ha : a ∈ wallRays w) :
    wallCurveRayBoundaryMap K w a ha ≫ rayBoundaryInclusion K a = wallCurveInclusion K w :=
  IsClosedImmersion.lift_fac _ _ _

theorem wallCurveRayBoundaryMap_isClosedImmersion (w : WallIndex) (a : Fin 6) (ha : a ∈ wallRays w) :
    IsClosedImmersion (wallCurveRayBoundaryMap K w a ha) := by
  let j := wallCurveRayBoundaryMap K w a ha
  let a₀ := rayBoundaryInclusion K a
  letI : IsClosedImmersion (j ≫ a₀) :=
    (wallCurveRayBoundaryMap_comp K w a ha).symm ▸ wallCurveInclusion_isClosedImmersion K w
  exact IsClosedImmersion.of_comp j a₀

variable [CharZero K] [IsAlgClosed K]

local instance exceptionalLiftBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 7400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each exceptional sheet contains a closed lift of the ray-zero wall
curve. The lifted curves have pairwise disjoint images and project to
the same wall curve on the toric base. -/
theorem hBranchNormalization_exceptionalWallLifts {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z),
      (∀ g, IsClosedImmersion (c g)) ∧
      (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      Pairwise (fun g h => Disjoint (Set.range (c g)) (Set.range (c h))) := by
  obtain ⟨s, hClosed, hBase, hDisjoint⟩ := hBranchNormalization_boundaryClosedSheets K hζ hω
  have hRay : (0 : Fin 6) ∈ wallRays (0 : WallIndex) := by decide
  let j := wallCurveRayBoundaryMap K 0 0 hRay
  letI : IsClosedImmersion j := wallCurveRayBoundaryMap_isClosedImmersion K 0 0 hRay
  refine ⟨fun g => j ≫ s g, ?_, ?_, ?_⟩
  · intro g
    letI := hClosed g
    exact inferInstanceAs (IsClosedImmersion (j ≫ s g))
  · intro g
    rw [Category.assoc, hBase g]
    exact wallCurveRayBoundaryMap_comp K 0 0 hRay
  · intro g h hgh
    apply (hDisjoint hgh).mono
    · rintro _ ⟨x, rfl⟩
      exact ⟨j x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨j x, rfl⟩

end

end Uniruledness.AbelianCover
