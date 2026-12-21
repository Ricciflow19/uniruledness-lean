import Uniruledness.AbelianCover.NormalizationEffectivePushforwardCoordinates
import Uniruledness.AbelianCover.ExplicitComplexKummerCanonical
import Uniruledness.AbelianCover.ExplicitComplexKummerGeometry
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The effective-cone separation of the actual complex canonical cube
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA

noncomputable section

local instance canonicalSeparationBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance canonicalSeparationBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ
local instance canonicalSeparationBaseCompact : CompactSpace (toricScheme ℂ) := toricScheme_compactSpace ℂ
local instance canonicalSeparationBaseNoetherian : IsNoetherian (toricScheme ℂ) := by
  letI := toricStructureMap_smooth ℂ
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap ℂ)
  exact AlgebraicGeometry.IsNoetherian.mk

private abbrev X := toricScheme ℂ
private abbrev L := KummerField (hBranchRatio ℂ)
private abbrev Z := fieldNormalization X L
private abbrev p := fieldNormalizationMap X L

local instance canonicalSeparationFinite : IsFinite p := toricNormalizationMap_finite ℂ L
local instance canonicalSeparationCompact : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace p
local instance canonicalSeparationNoetherian : IsNoetherian Z := by
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  exact AlgebraicGeometry.IsNoetherian.mk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube of the actual threefold is the pullback of the
explicit toric canonical correction. The actual finite-pushforward
functional evaluates its associated Weil class to minus 27, whereas it
is nonnegative on the real effective cone. Its pushforward is outside
the closure of the effective pushforward cone. -/
theorem normalizationComplexCanonicalCube_effectiveSeparation
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    let D := toricCocycleCartierEquations ℂ (divisorUnitCocycle ℂ canonicalCubeBaseDivisor)
    let c := (normalizationCartierPullback X L U hU D).toWeilClass
    let q := normalizationRealWeilPushforwardCoordinates ℂ L U hU
    Nonempty (schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3 ≅
      (Scheme.Modules.pullback p).obj (cocycleGluedModule ℂ (divisorUnitCocycle ℂ canonicalCubeBaseDivisor))) ∧
    normalizationEffectiveWeilFunctional ℂ L U hU c = -27 ∧
    (∀ z ∈ realEffectiveWeilCone Z, 0 ≤ realWeilFunctional Z (normalizationEffectiveWeilFunctional ℂ L U hU) z) ∧
    realWeilClass Z c ∉ realEffectiveWeilCone Z ∧
    q (realWeilClass Z c) ∉ closure (q '' (realEffectiveWeilCone Z : Set _)) := by
  dsimp only
  refine ⟨hBranchNormalization_canonicalCube_pullback ℂ hBranchComplexCubeRoot_primitive,?_,
    realWeilFunctional_nonneg_of_mem Z (normalizationEffectiveWeilFunctional ℂ L U hU)
      (normalizationEffectiveWeilFunctional_nonneg ℂ L U hU),
    normalizationCanonicalCorrection_notMem_realEffectiveWeilCone ℂ L U hU,
    normalizationCanonicalCorrection_pushforward_notMem_closure ℂ L U hU⟩
  rw [normalizationEffectiveWeilFunctional_canonicalCorrection, hBranchComplexKummer_degree27] <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the canonical module topology on the real Weil class group, the
actual canonical cube is outside the closure of the effective cone. -/
theorem normalizationComplexCanonicalCube_notMem_closure_effectiveCone
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    letI : TopologicalSpace (RealWeilClassGroup Z) := moduleTopology ℝ (RealWeilClassGroup Z)
    let D := toricCocycleCartierEquations ℂ (divisorUnitCocycle ℂ canonicalCubeBaseDivisor)
    let c := (normalizationCartierPullback X L U hU D).toWeilClass
    realWeilClass Z c ∉ closure (realEffectiveWeilCone Z : Set (RealWeilClassGroup Z)) := by
  letI : TopologicalSpace (RealWeilClassGroup Z) := moduleTopology ℝ (RealWeilClassGroup Z)
  letI : IsModuleTopology ℝ (RealWeilClassGroup Z) := ⟨rfl⟩
  exact normalizationCanonicalCorrection_notMem_closure_realEffectiveWeilCone ℂ L U hU
    (IsModuleTopology.continuous_of_linearMap (realWeilFunctional Z (normalizationEffectiveWeilFunctional ℂ L U hU)))

end

end Uniruledness.AbelianCover
