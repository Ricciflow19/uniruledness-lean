import Uniruledness.AbelianCover.ToricGeometricChowCubic

/-!
# The presentation of Appendix A in genuine geometric divisor and point classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance geometricPresentationIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance geometricPresentationProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance geometricPresentationNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- An actual divisor class as a homogeneous element of the
geometric Chow ring. -/
def toricGeometricChowDivisor (a : WeilDivisorClassGroup (X := toricScheme K)) : ToricGeometricChowRing K :=
  (0,a,0,0)

/-- A genuine boundary divisor as a homogeneous geometric class. -/
def toricGeometricChowBoundary (a : Fin 6) : ToricGeometricChowRing K :=
  toricGeometricChowDivisor K (toricRayWeilClass K a)

/-- The three actual generators `P,Q,H` of the geometric Chow ring. -/
def toricGeometricChowGenerator (k : Fin 3) : ToricGeometricChowRing K :=
  toricGeometricChowDivisor K (toricGeometricDivisorBasis K k)

/-- The generic class comparison on homogeneous divisor classes. -/
theorem toricGeometricChowRingComparison_divisor (a : WeilDivisorClassGroup (X := toricScheme K)) :
    toricGeometricChowRingComparison K (toricGeometricChowDivisor K a) = (toricWeilFanChowEquiv K a).val := by
  change toricGeometricChowAddEquiv K (0,a,0,0) = _
  rw [toricGeometricChowAddEquiv_apply]
  simp

@[simp]
theorem toricGeometricChowRingComparison_boundary (a : Fin 6) :
    toricGeometricChowRingComparison K (toricGeometricChowBoundary K a) = chowClass (boundaryClass a) := by
  rw [toricGeometricChowBoundary,toricGeometricChowRingComparison_divisor,toricWeilFanChowEquiv_ray]

@[simp]
theorem toricGeometricChowRingComparison_generator (k : Fin 3) :
    toricGeometricChowRingComparison K (toricGeometricChowGenerator K k) = chowGenerator k := by
  rw [toricGeometricChowGenerator,toricGeometricChowRingComparison_divisor,toricGeometricDivisorBasis_fan]

/-- All five relations in equation (42) hold for the actual
geometric divisor classes. -/
theorem toricGeometricChowGenerator_relations :
    FanChowRelations (toricGeometricChowGenerator K 0) (toricGeometricChowGenerator K 1)
      (toricGeometricChowGenerator K 2) := by
  apply (fanChowRelations_iff_polynomials _ _ _).mpr
  intro i
  apply (toricGeometricChowRingComparison K).injective
  rw [map_zero]
  change (toricGeometricChowRingComparison K).toRingHom (fanChowPolynomial _ _ _ i) = 0
  rw [map_fanChowPolynomial]
  change fanChowPolynomial (toricGeometricChowRingComparison K (toricGeometricChowGenerator K 0))
    (toricGeometricChowRingComparison K (toricGeometricChowGenerator K 1))
    (toricGeometricChowRingComparison K (toricGeometricChowGenerator K 2)) i = 0
  simp only [toricGeometricChowRingComparison_generator]
  exact (fanChowRelations_iff_polynomials _ _ _).mp chowGenerator_relations i

/-- The map defined by evaluating the three generators of the
presentation at the actual geometric classes is precisely the
inverse of the full integral ring comparison. -/
theorem toricGeometricChowPresentationLift_eq :
    fanChowLift (toricGeometricChowGenerator K 0) (toricGeometricChowGenerator K 1)
      (toricGeometricChowGenerator K 2) (toricGeometricChowGenerator_relations K) =
        (toricGeometricChowRingComparison K).symm.toRingHom := by
  apply fanChowHom_ext
  intro i
  apply (toricGeometricChowRingComparison K).injective
  rw [fanChowLift_generator]
  change (toricGeometricChowRingComparison K) (![toricGeometricChowGenerator K 0,
    toricGeometricChowGenerator K 1,toricGeometricChowGenerator K 2] i) =
      (toricGeometricChowRingComparison K) ((toricGeometricChowRingComparison K).symm (chowGenerator i))
  rw [RingEquiv.apply_symm_apply]
  fin_cases i <;> exact toricGeometricChowRingComparison_generator K _

/-- The genuine zero-cycle class of an actual torus fixed point. -/
def toricGeometricChowFixedPoint (i : MaximalChart) : ToricGeometricChowRing K :=
  (0,0,0,toricZeroChowClass K (geometricPointCycle _ (toricFixedPoint K i) (toricFixedPoint_isClosed K i)))

/-- Every actual fixed point is sent to the normalized top generator. -/
theorem toricGeometricChowRingComparison_fixedPoint (i : MaximalChart) :
    toricGeometricChowRingComparison K (toricGeometricChowFixedPoint K i) = chowBasisElement 7 := by
  let z := toricZeroChowClass K (geometricPointCycle _ (toricFixedPoint K i) (toricFixedPoint_isClosed K i))
  change toricGeometricChowAddEquiv K (0,0,0,z) = _
  rw [toricGeometricChowAddEquiv_apply]
  simp only [zero_zsmul,map_zero,AddSubgroup.coe_zero,zero_add]
  change toricZeroChowDegree K z • chowBasisElement 7 = _
  rw [toricZeroChowDegree_class,geometricPointCycle_degree K (toricStructureMap K),one_zsmul]

/-- The normalization in Appendix A holds at the level of actual
point classes in the full geometric Chow ring. -/
theorem toricGeometricChow_boundary_normalization (i : MaximalChart) :
    toricGeometricChowBoundary K 2 * toricGeometricChowBoundary K 3 * toricGeometricChowBoundary K 5 =
      toricGeometricChowFixedPoint K i := by
  apply (toricGeometricChowRingComparison K).injective
  simp only [map_mul,toricGeometricChowRingComparison_boundary,toricGeometricChowRingComparison_fixedPoint]
  exact chowBoundary_normalization

end

end Uniruledness.AbelianCover
