import Uniruledness.AbelianCover.ToricBoundaryPairChowComparison
import Uniruledness.AppendixA.ToricChowDivisors

/-!
# The bilinear intersection of divisor classes computed by proper
boundary intersections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance divisorProductIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance divisorProductProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance divisorProductNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The fan product of geometric Weil classes belongs to the
degree-two homogeneous subgroup. -/
theorem toricWeilFanProduct_mem_curves
    (a b : WeilDivisorClassGroup (X := toricScheme K)) :
    (toricWeilFanChowEquiv K a).val * (toricWeilFanChowEquiv K b).val ∈ fanChowCurves := by
  obtain ⟨d,rfl⟩ := invariantWeilClass_surjective K a
  obtain ⟨e,rfl⟩ := invariantWeilClass_surjective K b
  rw [toricWeilFanChowEquiv_invariant,toricWeilFanChowEquiv_invariant]
  exact chowClass_mul_mem_fanChowCurves (classCoordinates d) (classCoordinates e)

/-- The bilinear extension to actual divisor classes of the proper
boundary intersections. -/
def toricGeometricDivisorProduct
    (a b : WeilDivisorClassGroup (X := toricScheme K)) : ToricCurveChowGroup K :=
  (toricGeometricFanCurveEquiv K).symm
    ⟨(toricWeilFanChowEquiv K a).val * (toricWeilFanChowEquiv K b).val,
      toricWeilFanProduct_mem_curves K a b⟩

theorem toricGeometricDivisorProduct_fan
    (a b : WeilDivisorClassGroup (X := toricScheme K)) :
    (toricGeometricFanCurveEquiv K (toricGeometricDivisorProduct K a b)).val =
      (toricWeilFanChowEquiv K a).val * (toricWeilFanChowEquiv K b).val := by
  unfold toricGeometricDivisorProduct
  rw [AddEquiv.apply_symm_apply]

theorem toricGeometricDivisorProduct_add_left
    (a b c : WeilDivisorClassGroup (X := toricScheme K)) :
    toricGeometricDivisorProduct K (a+b) c =
      toricGeometricDivisorProduct K a c + toricGeometricDivisorProduct K b c := by
  apply (toricGeometricFanCurveEquiv K).injective
  apply Subtype.ext
  rw [map_add,toricGeometricDivisorProduct_fan]
  change _ = _ + _
  rw [toricGeometricDivisorProduct_fan,toricGeometricDivisorProduct_fan]
  simp [map_add,add_mul]

theorem toricGeometricDivisorProduct_comm
    (a b : WeilDivisorClassGroup (X := toricScheme K)) :
    toricGeometricDivisorProduct K a b = toricGeometricDivisorProduct K b a := by
  apply (toricGeometricFanCurveEquiv K).injective
  apply Subtype.ext
  rw [toricGeometricDivisorProduct_fan,toricGeometricDivisorProduct_fan,mul_comm]

theorem toricGeometricDivisorProduct_add_right
    (a b c : WeilDivisorClassGroup (X := toricScheme K)) :
    toricGeometricDivisorProduct K a (b+c) =
      toricGeometricDivisorProduct K a b + toricGeometricDivisorProduct K a c := by
  rw [toricGeometricDivisorProduct_comm K a (b+c),toricGeometricDivisorProduct_add_left,
    toricGeometricDivisorProduct_comm K b a,toricGeometricDivisorProduct_comm K c a]

/-- The sum of actual proper boundary pair intersections with their
integer multiplicities. This is a geometric representative when the
two boundary combinations have disjoint supports. -/
def toricBoundaryCombinationIntersection (d e : InvariantDivisor) : ToricCurveChowGroup K :=
  ∑ a : Fin 6, ∑ b : Fin 6, (d a * e b) • toricBoundaryPairChowClass K a b

private theorem toricWeilFanClass_sum (d : InvariantDivisor) :
    (toricWeilFanChowEquiv K (invariantWeilClass K d)).val =
      ∑ a : Fin 6, d a • chowClass (boundaryClass a) := by
  rw [invariantWeilClass_eq_sum,map_sum]
  change (fanChowDivisors.subtype) (∑ a : Fin 6, toricWeilFanChowEquiv K (d a • toricRayWeilClass K a)) = _
  simp only [map_sum,map_zsmul,AddSubgroup.subtype_apply,toricWeilFanChowEquiv_ray]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For all integer boundary combinations with disjoint supports,
the divisor product is exactly the sum of their actual pair
intersections. -/
theorem toricGeometricDivisorProduct_disjoint_boundaries
    (d e : InvariantDivisor) (h : ∀ a : Fin 6, d a * e a = 0) :
    toricGeometricDivisorProduct K (invariantWeilClass K d) (invariantWeilClass K e) =
      toricBoundaryCombinationIntersection K d e := by
  apply (toricGeometricFanCurveEquiv K).injective
  apply Subtype.ext
  rw [toricGeometricDivisorProduct_fan,toricWeilFanClass_sum,toricWeilFanClass_sum]
  unfold toricBoundaryCombinationIntersection
  simp only [map_sum,map_zsmul]
  change (∑ a : Fin 6, d a • chowClass (boundaryClass a)) *
    (∑ b : Fin 6, e b • chowClass (boundaryClass b)) =
      (fanChowCurves.subtype (∑ a : Fin 6, ∑ b : Fin 6, (d a * e b) •
        toricGeometricFanCurveEquiv K (toricBoundaryPairChowClass K a b)))
  simp only [map_sum,map_zsmul,AddSubgroup.subtype_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases he : a = b
  · subst b
    have h0 : (d a * e a : ℤ) = 0 := h a
    rcases mul_eq_zero.mp h0 with hd | he
    · simp [hd]
    · simp [he]
  · rw [toricBoundaryPairChowClass_fan K a b he]
    simp only [zsmul_eq_mul,Int.cast_mul]
    ring

end

end Uniruledness.AbelianCover
