import Uniruledness.AbelianCover.ExceptionalWallConormalDegrees
import Uniruledness.AbelianCover.WallCotangentChernDegree

/-!
# The Chern traces of the actual exceptional ideal transitions
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalChernBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Chern traces of the exceptional divisor transition
differentials on the lifted walls give the intersection matrix over
the coefficient field. -/
theorem hBranchNormalization_exceptionalWallChernTrace {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z)),
      (∀ g, IsClosedImmersion (s g)) ∧
      (∀ g, IsClosedImmersion (c g)) ∧
      (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      ∀ g h,
        let M := (Scheme.Modules.pullback (c g)).obj (closedSubschemeIdealModule (s h).ker)
        ∃ E : WallAffineFrames K M,
          -wallLaurentCotangentTrace K (unitDLog K (specStructureModuleIsoUnit
            ((wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0)))) =
            if g = h then -2 else 0 := by
  obtain ⟨s, c, hs, hc, hp, hd⟩ := hBranchNormalization_exceptionalWallConormalDegrees K hζ hω
  refine ⟨s, c, hs, hc, hp, fun g h => ?_⟩
  obtain ⟨E, hE⟩ := hd g h
  refine ⟨E, ?_⟩
  rw [wallLineBundle_cotangentTrace_degree]
  have hCast := congrArg (fun n : ℤ => (n : K)) hE
  by_cases hgh : g = h
  · simpa only [hgh, ite_true, Int.cast_neg, Int.cast_ofNat] using hCast
  · simpa only [hgh, ite_false, Int.cast_neg, Int.cast_zero] using hCast

end

end Uniruledness.AbelianCover
