import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryPairings
import Uniruledness.AbelianCover.NormalizationExceptionalIndividualCurvatureRestriction

/-!
# Expressing each diagonal exceptional pairing on the toric boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev G := ULift CoverCharacter
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal triple pairing for one exceptional divisor is the
canonical-normal mixed pairing on that sheet times (-4π). -/
theorem adaptedMixedCurvaturePairing_exceptional_diagonal
    (k : Fin 3) (v : Module.Basis (Fin 4) ℝ X)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (C : AtlasDeRhamTwo (c R) (A R)) (a : G) :
    ∃ F : ExceptionalSheetBoundaryAtlas R a,
      R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k v) C (R.curvatureClass a) (R.curvatureClass a) =
      F.surfacePairing v (F.restrictDeRhamTwo C) (F.restrictDeRhamTwo (R.curvatureClass a)) * (-4 * Real.pi) := by
  classical
  let b := rayZeroNormalRealBasis k v
  obtain ⟨F, hF⟩ := R.adaptedMixedCurvaturePairing_boundaryPreimage k v hAdapted C (R.curvatureClass a)
  rw [R.adaptedMixedCurvaturePairing_swap_first b R.boundaryPreimageCurvatureClass C,
    R.boundaryPreimageCurvatureClass_eq_sum] at hF
  let T := R.adaptedMixedCurvaturePairingLinear b C (R.curvatureClass a)
  change T (∑ g : G, R.curvatureClass g) = _ at hF
  have hTerm (g : G) (hg : g ≠ a) : T (R.curvatureClass g) = 0 :=
    R.adaptedMixedCurvaturePairing_off_diagonal b C hg
  rw [_root_.map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
    (fun g _ hg => hTerm g hg)] at hF
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun g _ hg => by
    rw [(F g).restrictDeRhamTwo_curvatureClass_of_ne hg.symm, (F g).surfacePairing_zero_right])] at hF
  exact ⟨F a, hF⟩

/-- The actual canonical cube pairing with the square of an exceptional
class is six times the surface pairing of P with itself, with the usual
(-4π) curvature normalization for the first divisor. -/
theorem canonicalCubeMixedCurvaturePairing_exceptional_diagonal
    (k : Fin 3) (v : Module.Basis (Fin 4) ℝ X)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (a : G) :
    let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
    ∃ F : ExceptionalSheetBoundaryAtlas R a,
      R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k v) C (R.curvatureClass a) (R.curvatureClass a) =
      6 * (F.surfacePairing v (F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩))
        (F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩))) * (-4 * Real.pi) := by
  let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
  obtain ⟨F, hF⟩ := R.adaptedMixedCurvaturePairing_exceptional_diagonal k v hAdapted C a
  refine ⟨F, hF.trans ?_⟩
  rw [F.restrictDeRhamTwo_canonicalCube, F.restrictDeRhamTwo_curvatureClass_self hAdapted]
  congr 1
  let P := F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩)
  change F.surfacePairingLinear v ((-2 : ℤ) • P) ((-3 : ℤ) • P) = _
  rw [map_zsmul]
  change (-3 : ℤ) • F.surfacePairing v P ((-2 : ℤ) • P) = 6 * F.surfacePairing v P P
  rw [F.surfacePairing_comm v P ((-2 : ℤ) • P)]
  change (-3 : ℤ) • F.surfacePairingLinear v P ((-2 : ℤ) • P) = _
  rw [map_zsmul]
  change (-3 : ℤ) • ((-2 : ℤ) • F.surfacePairing v P P) = _
  norm_num [zsmul_eq_mul]
  ring

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
