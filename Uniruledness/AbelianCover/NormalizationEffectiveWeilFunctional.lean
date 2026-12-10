import Uniruledness.AbelianCover.CanonicalCubeRationalFrames
import Uniruledness.AbelianCover.NormalizationCartierPullback
import Uniruledness.AbelianCover.ToricCodimensionOneStalk
import Uniruledness.AbelianCover.ToricNormalization
import Uniruledness.AbelianCover.ToricWeilEffectiveCoordinates

/-!
# An effective-divisor obstruction on the normalized threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationEffectiveBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance normalizationEffectiveBaseCompact : CompactSpace (toricScheme K) := toricScheme_compactSpace K
local instance normalizationEffectiveBaseNoetherian : IsNoetherian (toricScheme K) := by
  letI := toricStructureMap_smooth K
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  exact AlgebraicGeometry.IsNoetherian.mk

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable (L : Type u) [Field L] [Algebra (F K) L] [FiniteDimensional (F K) L] [CharZero (F K)]

private abbrev Z := fieldNormalization (X K) L
private abbrev p := fieldNormalizationMap (X K) L

local instance normalizationEffectiveFinite : IsFinite (p K L) := toricNormalizationMap_finite K L
local instance normalizationEffectiveCompact : CompactSpace (Z K L) :=
  QuasiCompact.compactSpace_of_compactSpace (p K L)
local instance normalizationEffectiveNoetherian : IsNoetherian (Z K L) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (p K L)
  exact AlgebraicGeometry.IsNoetherian.mk

variable (U : (X K).Opens) [Nonempty U] (hU : IsAffineOpen U)

/-- The toric effective-cone functional composed with the actual finite pushforward. -/
def normalizationEffectiveWeilFunctional : WeilDivisorClassGroup (X := Z K L) →+ ℤ :=
  (toricWeilEffectiveFunctional K).comp
    (normalizationWeilClassPushforward (X K) L U hU (toricStalk_isDiscreteValuationRing K))

/-- Every effective Weil divisor on the normalization has nonnegative functional value. -/
theorem normalizationEffectiveWeilFunctional_nonneg (D : AlgebraicCycle.weilDivisors (Z K L) ℤ)
    (hD : ∀ x, 0 ≤ D.val x) :
    0 ≤ normalizationEffectiveWeilFunctional K L U hU
      (QuotientAddGroup.mk' (principalWeilDivisor (X := Z K L)).range D) := by
  change 0 ≤ toricWeilEffectiveFunctional K
    (normalizationWeilClassPushforward (X K) L U hU (toricStalk_isDiscreteValuationRing K)
      (QuotientAddGroup.mk' (principalWeilDivisor (X := Z K L)).range D))
  rw [normalizationWeilClassPushforward, weilClassPushforward_mk]
  exact toricWeilEffectiveFunctional_nonneg K _ (weilCyclePushforward_nonneg (p K L) D hD)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back canonical correction has functional value minus
the degree of the cover. -/
theorem normalizationEffectiveWeilFunctional_canonicalCorrection :
    let D := toricCocycleCartierEquations K (divisorUnitCocycle K canonicalCubeBaseDivisor)
    normalizationEffectiveWeilFunctional K L U hU
      (normalizationCartierPullback (X K) L U hU D).toWeilClass = -(Module.finrank (F K) L : ℤ) := by
  let D := toricCocycleCartierEquations K (divisorUnitCocycle K canonicalCubeBaseDivisor)
  let n := Module.finrank (F K) L
  have hD : D.toWeilClass = geometricWeilClassEquiv K ![-3, 0, 2] := by
    symm
    change weilClassOfCoordinates K ![-3, 0, 2] = _
    rw [weilClassOfCoordinates_eq_lift]
    apply toricCocycleWeilClass_eq_of_coordinates
    rw [ToricUnitCocycle.coordinates_divisor, ToricUnitCocycle.coordinates_divisor,
      classCoordinates_lift, canonicalCubeBaseDivisor_coordinates]
    decide
  change toricWeilEffectiveFunctional K
    (normalizationWeilClassPushforward (X K) L U hU (toricStalk_isDiscreteValuationRing K)
      (normalizationCartierPullback (X K) L U hU D).toWeilClass) = -(n : ℤ)
  rw [RationalCartierEquations.toWeilClass, normalizationWeilClassPushforward, weilClassPushforward_mk,
    normalizationWeilCyclePushforward_cartierPullback (X K) L U hU (toricStalk_isDiscreteValuationRing K),
    map_nsmul, map_nsmul]
  change n • toricWeilEffectiveFunctional K D.toWeilClass = -(n : ℤ)
  rw [hD, toricWeilEffectiveFunctional_threeL]
  simp [nsmul_eq_mul]

end

end Uniruledness.AbelianCover
