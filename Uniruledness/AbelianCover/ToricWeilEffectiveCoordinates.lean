import Uniruledness.AppendixA.ToricWeilClassGeneration
import Uniruledness.AppendixA.CocycleSections

/-!
# Effective classes in the geometric Weil coordinates of the toric base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K]

local instance toricWeilEffectiveIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance toricWeilEffectiveNoetherian : IsNoetherian (toricScheme K) := by
  letI := toricStructureMap_smooth K
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

set_option maxRecDepth 2048 in
set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The effective cone inequalities characterize actual effective
Weil representatives in the three geometric toric coordinates. -/
theorem toricWeilClassOfCoordinates_effective_iff (p : Character) :
    (∃ E : AlgebraicCycle.weilDivisors (toricScheme K) ℤ, (∀ x, 0 ≤ E.val x) ∧
      QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range E =
        geometricWeilClassEquiv K p) ↔
      let a := effectiveCoordinates ⟨p 0, p 1, p 2⟩
      0 ≤ a.x ∧ 0 ≤ a.y ∧ 0 ≤ a.z := by
  let d := liftCoordinates ⟨p 0, p 1, p 2⟩
  let c := divisorUnitCocycle K d
  have h : geometricWeilClassEquiv K p = toricCocycleWeilClass K c :=
    weilClassOfCoordinates_eq_lift K p
  rw [h, ← toricCocycle_hasNonzeroSection_iff_effectiveWeilClass,
    ToricUnitCocycle.hasNonzeroSection_iff_effectiveCoordinates]
  have he : c.coordinates = ⟨p 0, p 1, p 2⟩ :=
    (ToricUnitCocycle.coordinates_divisor (R := K) d).trans (classCoordinates_lift _)
  rw [he]

/-- The effective-cone functional used by the non-pseudoeffectivity argument. -/
def toricWeilEffectiveFunctional : WeilDivisorClassGroup (X := toricScheme K) →+ ℤ where
  toFun c :=
    let p := (geometricWeilClassEquiv K).symm c
    p 0 + 2 * p 1 + p 2
  map_zero' := by simp
  map_add' a b := by simp only [map_add, Pi.add_apply]; ring

/-- The functional is nonnegative on every geometric effective divisor. -/
theorem toricWeilEffectiveFunctional_nonneg (D : AlgebraicCycle.weilDivisors (toricScheme K) ℤ)
    (hD : ∀ x, 0 ≤ D.val x) :
    0 ≤ toricWeilEffectiveFunctional K (QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range D) := by
  let q := QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range
  let p := (geometricWeilClassEquiv K).symm (q D)
  have hx := (toricWeilClassOfCoordinates_effective_iff K p).mp
    ⟨D, hD, ((geometricWeilClassEquiv K).apply_symm_apply (q D)).symm⟩
  exact hx.2.1

/-- The integral class `3L` is strictly negative for this effective-cone functional. -/
theorem toricWeilEffectiveFunctional_threeL :
    toricWeilEffectiveFunctional K (geometricWeilClassEquiv K ![-3, 0, 2]) = -1 := by
  change ((geometricWeilClassEquiv K).symm (geometricWeilClassEquiv K ![-3, 0, 2])) 0 +
    2 * ((geometricWeilClassEquiv K).symm (geometricWeilClassEquiv K ![-3, 0, 2])) 1 +
    ((geometricWeilClassEquiv K).symm (geometricWeilClassEquiv K ![-3, 0, 2])) 2 = -1
  rw [AddEquiv.symm_apply_apply] <;> decide

end

end Uniruledness.AbelianCover
