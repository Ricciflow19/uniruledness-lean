import Uniruledness.AbelianCover.ExceptionalDivisorDerivedCoordinates
import Uniruledness.AbelianCover.ToricDerivedWallBasis

/-!
# Coordinates of algebraic cotangent classes of the explicit threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalDerivedBasisIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance exceptionalDerivedBasisHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev g := p K ≫ f K
private abbrev S := moduleHOne (schemeRelativeCotangentSheaf K (f K))
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf K (g K))

/-- The three coordinates of an algebraic base class, obtained by
evaluation on the invariant curves dual to the Cartier generators. -/
def toricBaseDivisorCoordinateEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (f K)
    S K ≃ₗ[K] (Fin 3 → K) :=
  toricDerivedWallCoordinatesEquiv K (toricCechChartOpen K) (toricCechIntersection_isAffine K)
    (toricCechChartOpen_iSup K) hξ

set_option maxRecDepth 2048 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every algebraic cotangent class of the cover has unique coordinates:
three measured by the base walls and 27 exceptional coefficients whose sum is zero. -/
theorem hBranchNormalization_exceptionalDivisorDerivedCoordinateBasis
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (g K)
    ∃ (s : CoverCharacter → (rayBoundary K 0 ⟶ Z K))
      (n : ℕ) (U : Fin n → (Z K).Opens),
      (∀ i, IsClosedImmersion (s i)) ∧ (∀ i, s i ≫ p K = rayBoundaryInclusion K 0) ∧
      ∃ (hU : iSup U = ⊤) (hA : ∀ T : Finset (Fin n), T.Nonempty → IsAffineOpen (T.inf U))
        (frames : ∀ i j, (closedSubschemeIdealModule (s i).ker).restrict (U j).ι ≅
          structureModule (U j).toScheme)
        (a : CoverCharacter → H K),
        (∀ i, a i = -schemeLineFrameDerivedChernClass K (g K) (closedSubschemeIdealModule (s i).ker)
          U hA hU (fun j => schemeLineFrameOfTrivialization _ (U j) (frames i j))) ∧
        ∃ e : ((Fin 3 → K) × characterAugmentation K) ≃ₗ[K] H K,
          ∀ v u, e (v, u) =
            normalizationDerivedBasePullback K ((toricBaseDivisorCoordinateEquiv K hξ).symm v) +
              exceptionalCombination a u := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  obtain ⟨s, n, U, hs, hp, hU, hA, E, a, ha, e, he⟩ :=
    hBranchNormalization_exceptionalDivisorDerivedCoordinates K hξ hω
  let b := toricBaseDivisorCoordinateEquiv K hξ
  let T := b.symm.prodCongr (LinearEquiv.refl K (characterAugmentation K))
  refine ⟨s, n, U, hs, hp, hU, hA, E, a, ha, T.trans e, ?_⟩
  intro v u
  exact he (b.symm v) u

end

end Uniruledness.AbelianCover
