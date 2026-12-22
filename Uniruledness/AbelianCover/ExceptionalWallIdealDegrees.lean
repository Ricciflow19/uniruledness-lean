import Uniruledness.AbelianCover.ClosedSubschemeIdealOffSupport
import Uniruledness.AbelianCover.ExceptionalWallCrossIdeals
import Uniruledness.AbelianCover.WallTrivialModuleDegree

/-!
# Degrees of the exceptional ideals on other lifted wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalWallIdealDegreeIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the distinguished lifted wall curve in one sheet, the ideal
line of any other exceptional sheet has degree zero. -/
theorem hBranchNormalization_exceptionalWallIdealCrossDegree {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z)),
      (∀ g, IsClosedImmersion (s g)) ∧
      (∀ g, IsClosedImmersion (c g)) ∧
      (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      ∀ g h, g ≠ h →
        let M := (Scheme.Modules.pullback (c g)).obj (closedSubschemeIdealModule (s h).ker)
        ∃ E : WallAffineFrames K M, wallLineBundleDegree K E = 0 := by
  obtain ⟨s, c, hs, hc, hp, hOff⟩ := hBranchNormalization_exceptionalWallCrossIdeals K hζ hω
  refine ⟨s, c, hs, hc, hp, ?_⟩
  intro g h hne
  let e := pullbackClosedSubschemeIdealIsoUnit (c g) (s h).ker (hOff g h hne)
  let E := fun i : Fin 2 => pullbackFrame (wallAffineChart K 0 i) e
  exact ⟨E, wallLineBundleDegree_eq_zero_of_isoUnit K e E⟩

end

end Uniruledness.AbelianCover
