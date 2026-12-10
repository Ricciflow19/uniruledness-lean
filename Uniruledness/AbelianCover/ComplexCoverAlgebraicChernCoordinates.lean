import Mathlib.Analysis.Complex.Polynomial.Basic
import Uniruledness.AbelianCover.ComplexCotangentRealCoordinateForm
import Uniruledness.AbelianCover.ExceptionalDivisorDerivedCoordinateBasis
import Uniruledness.AbelianCover.NormalizationStructureHOne

/-!
# The algebraic Chern coordinates of the complex threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

noncomputable section

local instance complexChernCoordinatesBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance complexChernCoordinatesCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ
local instance complexChernCoordinatesHasExt (X : Scheme.{0}) : HasExt.{0} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev f := toricStructureMap ℂ
private abbrev g := p ≫ f
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf ℂ g)

private def ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem ξ_primitive : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex cover has vanishing first structure cohomology and
algebraic cotangent coordinates given by the three numerical wall
coordinates and the exceptional augmentation. Real coefficients in
these coordinates give a real subspace of dimension 29. -/
theorem hBranchComplexKummer_algebraicChernCoordinates :
    letI := schemeModuleGroundLinear ℂ f
    letI := schemeModuleGroundLinear ℂ g
    letI : Module ℝ H := Module.compHom H Complex.ofRealHom
    letI : IsScalarTower ℝ ℂ H := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    Subsingleton (moduleHOne (structureModule Z)) ∧
      ∃ (s : CoverCharacter → (rayBoundary ℂ 0 ⟶ Z))
        (n : ℕ) (U : Fin n → Z.Opens),
        (∀ i, IsClosedImmersion (s i)) ∧ (∀ i, s i ≫ p = rayBoundaryInclusion ℂ 0) ∧
        ∃ (hU : iSup U = ⊤) (hA : ∀ T : Finset (Fin n), T.Nonempty → IsAffineOpen (T.inf U))
          (frames : ∀ i j, (closedSubschemeIdealModule (s i).ker).restrict (U j).ι ≅
            structureModule (U j).toScheme)
          (a : CoverCharacter → H),
          (∀ i, a i = -schemeLineFrameDerivedChernClass ℂ g (closedSubschemeIdealModule (s i).ker)
            U hA hU (fun j => schemeLineFrameOfTrivialization _ (U j) (frames i j))) ∧
          ∃ e : ((Fin 3 → ℂ) × characterAugmentation ℂ) ≃ₗ[ℂ] H,
            (∀ v u, e (v, u) = normalizationDerivedBasePullback ℂ
              ((toricBaseDivisorCoordinateEquiv ℂ ξ_primitive).symm v) + exceptionalCombination a u) ∧
            Module.finrank ℝ (cotangentRealCoordinateForm e) = 29 := by
  letI := schemeModuleGroundLinear ℂ f
  letI := schemeModuleGroundLinear ℂ g
  letI : Module ℝ H := Module.compHom H Complex.ofRealHom
  letI : IsScalarTower ℝ ℂ H := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨s, n, U, hs, hp, hU, hA, E, a, ha, e, he⟩ :=
    hBranchNormalization_exceptionalDivisorDerivedCoordinateBasis ℂ ξ_primitive hBranchComplexCubeRoot_primitive
  exact ⟨hBranchComplexKummer_structureModule_HOne,
    s, n, U, hs, hp, hU, hA, E, a, ha, e, he, cotangentRealCoordinateForm_finrank e⟩

end

end Uniruledness.AbelianCover
