import Uniruledness.AbelianCover.ExceptionalDerivedChernWallPairing
import Uniruledness.AbelianCover.NormalizationDerivedWallCoordinateSplitting

/-!
# Algebraic cotangent coordinates from the actual exceptional divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalCoordinateIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance exceptionalCoordinateHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev g := p K ≫ f K
private abbrev S := moduleHOne (schemeRelativeCotangentSheaf K (f K))
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf K (g K))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first algebraic cotangent group splits into base pullbacks
and coefficient-sum-zero combinations of actual exceptional divisor classes. -/
theorem hBranchNormalization_exceptionalDivisorDerivedCoordinates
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
        ∃ e : (S K × characterAugmentation K) ≃ₗ[K] H K,
          ∀ x u, e (x, u) = normalizationDerivedBasePullback K x + exceptionalCombination a u := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  obtain ⟨s, c, n, U, hs, hsp, hc, hcp, hU, hA, frames, a, l, ha, hPair, _, hTrace⟩ :=
    hBranchNormalization_exceptionalDerivedChernWallPairing K hξ hω
  let e : CoverCharacter ≃ ULift.{u} CoverCharacter := Equiv.ulift.symm
  let classes : CoverCharacter → H K := a ∘ e
  let curves : CoverCharacter → (wallCurve K 0 ⟶ Z K) := c ∘ e
  let hImm (i : CoverCharacter) : IsClosedImmersion (curves i) := hc (e i)
  let hC (i : CoverCharacter) : curves i ≫ p K = wallCurveInclusion K 0 := hcp (e i)
  have hP (i j : CoverCharacter) :
      letI := hImm i
      normalizationDerivedLiftedWallPairing K U hA hU 0 (curves i) (hC i) (classes j) =
        if j = i then -2 else 0 := by
    letI := hImm i
    obtain ⟨_, _, he⟩ := hTrace (e i)
    have hL : normalizationDerivedLiftedWallPairing K U hA hU 0 (curves i) (hC i) = l (e i) :=
      he.symm
    rw [hL]
    by_cases hij : j = i
    · subst j
      simpa [classes] using hPair (e i) (e i)
    · have hij' : e i ≠ e j := fun h => hij (e.injective h).symm
      simpa only [classes, Function.comp_apply, hij, hij', ite_false] using hPair (e i) (e j)
  let E := normalizationDerivedWallCoordinateEquiv K U hA hU hξ curves hC hImm classes hP
  exact ⟨s ∘ e, n, U, fun i => hs (e i), fun i => hsp (e i), hU, hA,
    fun i => frames (e i), classes, fun i => ha (e i), E, fun _ _ => rfl⟩

end

end Uniruledness.AbelianCover
