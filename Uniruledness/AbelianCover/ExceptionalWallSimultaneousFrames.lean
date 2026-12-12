import Uniruledness.AbelianCover.ExceptionalSheetAffineFrames
import Uniruledness.AbelianCover.ExceptionalWallConormalDegrees

/-!
# One family of exceptional sheets with both global and wall frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalWallFramesBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same exceptional sheet family supports simultaneous affine
frames of its ideals and the diagonal wall-degree pairing. -/
theorem hBranchNormalization_exceptionalWallSimultaneousFrames
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z))
      (n : ℕ) (V : Fin n → Z.Opens) (ρ : Fin n → MaximalChart),
      (∀ g, IsClosedImmersion (s g)) ∧ (∀ g, s g ≫ p = rayBoundaryInclusion K 0) ∧
      (∀ g, IsClosedImmersion (c g)) ∧ (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      (iSup V = ⊤) ∧ (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ p ⁻¹ᵁ toricCechChartOpen K (ρ i)) ∧
      (∀ g i, Nonempty ((closedSubschemeIdealModule (s g).ker).restrict (V i).ι ≅
        structureModule (V i).toScheme)) ∧
      ∀ g h, let M := (Scheme.Modules.pullback (c g)).obj (closedSubschemeIdealModule (s h).ker)
        ∃ E : WallAffineFrames K M, -wallLineBundleDegree K E = if g = h then -2 else 0 := by
  obtain ⟨s, c, hs, hp, hc, hcp, hFrames, hDegree⟩ :=
    hBranchNormalization_exceptionalWallConormalDegreesWithSheetFrames K hξ hω
  obtain ⟨n, V, ρ, hV, hAff, hRef, hE⟩ := hBranchNormalization_finiteAffineRefinement_trivializes K
    (fun g => closedSubschemeIdealModule (s g).ker) hFrames
  exact ⟨s, c, n, V, ρ, hs, hp, hc, hcp, hV, hAff, hRef, hE, hDegree⟩

end

end Uniruledness.AbelianCover
