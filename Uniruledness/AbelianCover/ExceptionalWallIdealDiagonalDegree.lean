import Uniruledness.AbelianCover.ExceptionalWallIdealSelfComparison
import Uniruledness.AbelianCover.LiftedWallDegrees

/-!
# The exceptional conormal degree from the boundary ideal comparison
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalWallDiagonalIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev B := closedSubschemeIdealModule ((rayBoundaryIdeal K 0).comap (p K))
private abbrev A := cocycleGluedModule K (divisorUnitCocycle K (-boundaryDivisor 0))

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback comparison for the full boundary ideal gives degree
two for the conormal ideal along each sheet's own lifted wall curve. -/
theorem hBranchNormalization_exceptionalWallIdealDiagonalDegree {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3)
    (e : B K ≅ (Scheme.Modules.pullback (p K)).obj (A K)) :
    let Z := toricKummerCover K (hBranchRatio K)
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z)),
      (∀ g, IsClosedImmersion (s g)) ∧
      (∀ g, IsClosedImmersion (c g)) ∧
      (∀ g, c g ≫ p K = wallCurveInclusion K 0) ∧
      ∀ g, let M := (Scheme.Modules.pullback (c g)).obj (closedSubschemeIdealModule (s g).ker)
        ∃ E : WallAffineFrames K M, wallLineBundleDegree K E = 2 := by
  obtain ⟨s, c, hs, hc, hp, hLocal⟩ := hBranchNormalization_exceptionalWallIdealSelfComparison K hζ hω
  refine ⟨s, c, hs, hc, hp, ?_⟩
  intro g
  obtain ⟨d⟩ := hLocal g
  let φ := d ≪≫ (Scheme.Modules.pullback (c g)).mapIso e
  let F := pulledBackDivisor_liftedWallFrames K (p K) (-boundaryDivisor 0) 0 (c g) (hp g)
  let E := fun i : Fin 2 => (Scheme.Modules.pullback (wallAffineChart K 0 i)).mapIso φ ≪≫ F i
  exact ⟨E, (wallLineBundleDegree_of_iso K φ E F).trans
    (pulledBackNegativeExceptionalBoundary_liftedWallDegree K (p K) (c g) (hp g) F)⟩

end

end Uniruledness.AbelianCover
