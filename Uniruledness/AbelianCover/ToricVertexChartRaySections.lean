import Uniruledness.AbelianCover.HolomorphicLineSectionFrameChange
import Uniruledness.AbelianCover.NormalizationExceptionalSheetComplexHomeomorph
import Uniruledness.AbelianCover.ToricComplexRayEquationTransition
import Uniruledness.AbelianCover.ToricVertexChartDivisorTransitions

/-!
# The canonical section of a toric ray line in arbitrary vertex frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- A ray absent from a vertex chart has local divisor equation one. -/
theorem vertexChart_rayEquation_eq_one (i : MaximalChart) (a : Fin 6) (ha : a ∉ chartFacets i) :
    rayEquation ℂ (Finset.Subset.rfl : chartFacets i ⊆ _) a = 1 := by
  have hC : (rayExponent (Finset.Subset.rfl : chartFacets i ⊆ _) a : Character) = 0 := by
    apply character_eq_of_chartPairings_eq i
    intro b hb
    rw [rayExponent_pairing Finset.Subset.rfl a hb, map_zero,
      if_neg (fun h : b = a => ha (h ▸ hb))]
  rw [rayEquation, show rayExponent (Finset.Subset.rfl : chartFacets i ⊆ _) a = 0 from Subtype.ext hC,
    AddMonoidAlgebra.one_def]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A ray equation evaluates to zero precisely on the corresponding toric boundary. -/
theorem toricComplexVertexMap_mem_rayBoundary_iff (a : Fin 6) (i : MaximalChart) (z : V) :
    toricComplexPointSupport (toricComplexVertexMap i z) ∈ rayBoundarySet ℂ a ↔
      toricComplexChartEvaluation i z (rayEquation ℂ Finset.Subset.rfl a) = 0 := by
  rw [toricComplexPointSupport, toricComplexPointMorphism_vertex]
  let e := toricComplexChartEvaluation i z
  have hSpec : complexAffinePoint z ≫ hBranchPolynomialChart ℂ i =
      Spec.map (CommRingCat.ofHom e) ≫ maximalChartInclusion ℂ i := by
    rw [hBranchPolynomialChart, ← Category.assoc, complexAffinePoint, ← Spec.map_comp]
    rfl
  rw [hSpec]
  change maximalChartInclusion ℂ i (Spec.map (CommRingCat.ofHom e) (IsLocalRing.closedPoint ℂ)) ∈ _ ↔ _
  rw [maximalChartInclusion_mem_rayBoundarySet_iff]
  change Spec.map (CommRingCat.ofHom e) (IsLocalRing.closedPoint ℂ) ∈
    PrimeSpectrum.zeroLocus {rayEquation ℂ Finset.Subset.rfl a} ↔ _
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change e (rayEquation ℂ Finset.Subset.rfl a) ∈ (IsLocalRing.closedPoint ℂ).asIdeal ↔ _
  rw [show IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) from Subsingleton.elim _ _]
  rfl

namespace ToricVertexChartData

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {c : I → OpenPartialHomeomorph M E} {f : M → toricComplexPoints}
  (D : ∀ i, ToricVertexChartData (c i) f) (a : Fin 6)

/-- The canonical section vanishing on the pullback of a toric ray boundary. -/
def raySection : ChartHolomorphicLineSection c (ToricVertexChartData.transition D (boundaryDivisor a)) where
  coefficient i x := toricComplexChartEvaluation (D i).vertex ((D i).coordinates x) (rayEquation ℂ Finset.Subset.rfl a)
  analyticAt i x hx := by
    change AnalyticAt ℂ (fun y => MvPolynomial.aeval ((D i).coordinates y)
      (maximalChartRingEquiv ℂ (D i).vertex (rayEquation ℂ Finset.Subset.rfl a))) x
    exact (complexPolynomial_analyticAt _ _).comp ((D i).coordinates_analyticAt _ hx)
  transition i j p hi hj :=
    toricComplexRayEquation_frameChange a (D i).vertex (D j).vertex
      ((D i).coordinates (c i p)) ((D j).coordinates (c j p)) (ToricVertexChartData.image_eq D i j p hi hj)

theorem raySection_vanishes_iff (i : I) (x : E) (hx : x ∈ (c i).target) :
    (ToricVertexChartData.raySection D a).coefficient i x = 0 ↔
      toricComplexPointSupport (f ((c i).symm x)) ∈ rayBoundarySet ℂ a := by
  change toricComplexChartEvaluation (D i).vertex ((D i).coordinates x)
    (rayEquation ℂ Finset.Subset.rfl a) = 0 ↔ _
  rw [← (D i).projects x hx, toricComplexVertexMap_mem_rayBoundary_iff]

theorem raySection_eq_coordinate (i : I) (k : Fin 3) (hk : chartFacet (D i).vertex k = a) (x : E) :
    (ToricVertexChartData.raySection D a).coefficient i x = (D i).coordinates x k := by
  change MvPolynomial.aeval ((D i).coordinates x) (maximalChartRingEquiv ℂ (D i).vertex
    (rayEquation ℂ Finset.Subset.rfl a)) = _
  rw [← hk, maximalChartRingEquiv_rayEquation, MvPolynomial.aeval_X]

end ToricVertexChartData

end

end Uniruledness.AbelianCover
