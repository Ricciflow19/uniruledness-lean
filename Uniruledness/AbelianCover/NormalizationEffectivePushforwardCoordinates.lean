import Uniruledness.AbelianCover.NormalizationEffectiveWeilFunctional
import Uniruledness.AppendixA.ToricWeilLineBundleComparison

/-!
# The effective obstruction in the real toric pushforward coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance pushforwardCoordinateBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance pushforwardCoordinateBaseCompact : CompactSpace (toricScheme K) := toricScheme_compactSpace K
local instance pushforwardCoordinateBaseNoetherian : IsNoetherian (toricScheme K) := by
  letI := toricStructureMap_smooth K
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  exact AlgebraicGeometry.IsNoetherian.mk

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable (L : Type u) [Field L] [Algebra (F K) L] [FiniteDimensional (F K) L] [CharZero (F K)]

private abbrev Z := fieldNormalization (X K) L
private abbrev p := fieldNormalizationMap (X K) L

local instance pushforwardCoordinateFinite : IsFinite (p K L) := toricNormalizationMap_finite K L
local instance pushforwardCoordinateCompact : CompactSpace (Z K L) :=
  QuasiCompact.compactSpace_of_compactSpace (p K L)
local instance pushforwardCoordinateNoetherian : IsNoetherian (Z K L) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (p K L)
  exact AlgebraicGeometry.IsNoetherian.mk

variable (U : (X K).Opens) [Nonempty U] (hU : IsAffineOpen U)

private abbrev push :=
  normalizationWeilClassPushforward (X K) L U hU (toricStalk_isDiscreteValuationRing K)

private abbrev iv (c : WeilDivisorClassGroup (X := Z K L)) : Character :=
  (geometricWeilClassEquiv K).symm (push K L U hU c)

private def coordinate (j : Fin 3) : WeilDivisorClassGroup (X := Z K L) →+ ℤ where
  toFun c := iv K L U hU c j
  map_zero' := by simp only [iv, map_zero, Pi.zero_apply]
  map_add' a b := by simp only [iv, map_add, Pi.add_apply]

/-- The finite pushforward followed by the three geometric toric
coordinates, extended linearly to real Weil classes. -/
def normalizationRealWeilPushforwardCoordinates : RealWeilClassGroup (Z K L) →ₗ[ℝ] RealCartierCoordinates :=
  (realWeilFunctional (Z K L) (coordinate K L U hU 0)).prod
    ((realWeilFunctional (Z K L) (coordinate K L U hU 1)).prod
      (realWeilFunctional (Z K L) (coordinate K L U hU 2)))

theorem normalizationRealWeilPushforwardCoordinates_apply_integral
    (c : WeilDivisorClassGroup (X := Z K L)) :
    normalizationRealWeilPushforwardCoordinates K L U hU (realWeilClass (Z K L) c) =
      ((iv K L U hU c 0 : ℝ), (iv K L U hU c 1 : ℝ), (iv K L U hU c 2 : ℝ)) := by
  simp [normalizationRealWeilPushforwardCoordinates, realWeilFunctional_realWeilClass, coordinate]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real finite pushforward of an effective Weil cone class lies
in the closed boundary cone of the base. -/
theorem normalizationRealWeilPushforwardCoordinates_effective
    (z : RealWeilClassGroup (Z K L)) (hz : z ∈ realEffectiveWeilCone (Z K L)) :
    normalizationRealWeilPushforwardCoordinates K L U hU z ∈ boundaryEffectivePointedCone := by
  let q := normalizationRealWeilPushforwardCoordinates K L U hU
  have h : realEffectiveWeilCone (Z K L) ≤ boundaryEffectivePointedCone.comap q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    change q (realWeilClass (Z K L) (QuotientAddGroup.mk'
      (principalWeilDivisor (X := Z K L)).range D)) ∈ boundaryEffectivePointedCone
    rw [normalizationRealWeilPushforwardCoordinates_apply_integral]
    let c := QuotientAddGroup.mk' (principalWeilDivisor (X := Z K L)).range D
    let m := iv K L U hU c
    have hC : push K L U hU c = geometricWeilClassEquiv K m :=
      ((geometricWeilClassEquiv K).apply_symm_apply (push K L U hU c)).symm
    have hP : QuotientAddGroup.mk' (principalWeilDivisor (X := X K)).range
        (weilCyclePushforward (p K L) D) = push K L U hU c := rfl
    obtain ⟨h₁, h₂, h₃⟩ := (toricWeilClassOfCoordinates_effective_iff K m).mp
      ⟨weilCyclePushforward (p K L) D, weilCyclePushforward_nonneg (p K L) D hD,
        hP.trans hC⟩
    change 0 ≤ m 1 + m 2 at h₁
    change 0 ≤ m 0 + 2 * m 1 + m 2 at h₂
    change 0 ≤ m 0 + 2 * m 1 + 2 * m 2 at h₃
    apply (mem_realEffectiveBoundaryCone_iff (m 0 : ℝ) (m 1 : ℝ) (m 2 : ℝ)).mpr
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃⟩
  exact h hz

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical correction is separated from the closure of the
pushed-forward real effective Weil cone in the base's usual topology. -/
theorem normalizationCanonicalCorrection_pushforward_notMem_closure :
    let D := toricCocycleCartierEquations K (divisorUnitCocycle K canonicalCubeBaseDivisor)
    let c := (normalizationCartierPullback (X K) L U hU D).toWeilClass
    let q := normalizationRealWeilPushforwardCoordinates K L U hU
    q (realWeilClass (Z K L) c) ∉ closure (q '' (realEffectiveWeilCone (Z K L) : Set _)) := by
  dsimp only
  intro h
  have hSub : normalizationRealWeilPushforwardCoordinates K L U hU ''
      (realEffectiveWeilCone (Z K L) : Set _) ⊆ realEffectiveBoundaryCone := by
    rintro _ ⟨z, hz, rfl⟩
    exact normalizationRealWeilPushforwardCoordinates_effective K L U hU z hz
  have hMem := closure_minimal hSub realEffectiveBoundaryCone_isClosed h
  let D := toricCocycleCartierEquations K (divisorUnitCocycle K canonicalCubeBaseDivisor)
  let c := (normalizationCartierPullback (X K) L U hU D).toWeilClass
  let m := iv K L U hU c
  rw [normalizationRealWeilPushforwardCoordinates_apply_integral] at hMem
  have hp : 0 ≤ (m 0 : ℝ) + 2 * (m 1 : ℝ) + (m 2 : ℝ) :=
    ((mem_realEffectiveBoundaryCone_iff _ _ _).mp hMem).2.1
  have he : m 0 + 2 * m 1 + m 2 = -(Module.finrank (F K) L : ℤ) :=
    normalizationEffectiveWeilFunctional_canonicalCorrection K L U hU
  have hn : (0 : ℤ) < Module.finrank (F K) L := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank (F K) L)
  have hPos : (0 : ℤ) ≤ m 0 + 2 * m 1 + m 2 := by exact_mod_cast hp
  rw [he] at hPos
  exact (not_le_of_gt (neg_lt_zero.mpr hn)) hPos

end

end Uniruledness.AbelianCover
