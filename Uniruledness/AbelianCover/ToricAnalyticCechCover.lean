import Uniruledness.AbelianCover.NormalizationAnalyticCotangentDerivedComparison
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentDirectImage
import Uniruledness.AbelianCover.NormalizationRayZeroProjectionCharts

/-!
# The same toric affine cover in ordinary complex coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints

/-- The ordinary complex open of a maximal toric vertex chart. -/
def toricAnalyticVertexOpen (i : MaximalChart) : Opens Y :=
  ⟨(toricComplexVertexChart i).source, (toricComplexVertexChart i).open_source⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11300000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the actual chosen vertex atlas, an overlap is exactly the
coordinate open obtained by requiring the missing coordinates to be nonzero. -/
theorem toricComplexVertexMap_mem_toricAnalyticVertexOpen (i j : MaximalChart) (z : V) :
    toricComplexVertexMap i z ∈ toricAnalyticVertexOpen j ↔ z ∈ complexToricChartOverlap i j := by
  choose a _ hPoints hRange using toricComplexPoints_has_vertex_chart
  have hEq (i : MaximalChart) (z : V) : a i z = toricComplexVertexMap i z := by
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
    exact Subtype.ext ((hPoints i z).symm.trans (toricComplexVertexMap_schemePoint i z))
  change toricComplexVertexMap i z ∈ (toricComplexVertexChart j).source ↔ _
  rw [toricComplexVertexChart_source, ← hEq i z, ← show a j = toricComplexVertexMap j from funext (hEq j)]
  exact toricComplexPoints_vertex_chart_mem_range_iff hPoints hRange i j z

/-- The analytic vertex charts cover the complex toric base. -/
theorem toricAnalyticVertexOpen_iSup : iSup toricAnalyticVertexOpen = ⊤ := by
  apply top_unique
  intro q _
  obtain ⟨i, hi⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q
  apply Opens.mem_iSup.mpr
  refine ⟨i, ?_⟩
  change q ∈ (toricComplexVertexChart i).source
  rwa [toricComplexVertexChart_source]

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev f := normalizationComplexProjectionTopCat
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cover used to define actual analytification is the inverse
image of the ordinary complex toric vertex cover. -/
theorem normalizationToricAnalyticOpen_eq_vertexPreimage (i : MaximalChart) :
    normalizationToricAnalyticOpen i = f.frameHom (toricAnalyticVertexOpen i) := by
  letI := maximalChartInclusion_isOpenImmersion ℂ i
  ext q
  obtain ⟨j, z, hz⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1
    (normalizationComplexProjection q)
  change toricComplexVertexMap j z = normalizationComplexProjection q at hz
  have hTor : p (normalizationComplexPointSupport q) =
      (complexAffinePoint z ≫ hBranchPolynomialChart ℂ j) (IsLocalRing.closedPoint ℂ) :=
    normalizationComplexPointSupport_projection_in_vertex q j z hz.symm
  have hAe : complexAffinePoint z (IsLocalRing.closedPoint ℂ) =
      affineFieldPoint (MvPolynomial.aeval (R := ℂ) z).toRingHom := by
    rw [show IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) from Subsingleton.elim _ _]
    rfl
  change p (normalizationComplexPointSupport q) ∈ toricCechChartOpen ℂ i ↔
    normalizationComplexProjection q ∈ toricAnalyticVertexOpen i
  rw [hTor, Scheme.Hom.comp_apply, hAe, ← hz, toricComplexVertexMap_mem_toricAnalyticVertexOpen]
  change hBranchPolynomialChart ℂ j (affineFieldPoint (MvPolynomial.aeval (R := ℂ) z).toRingHom) ∈
    ((maximalChartInclusion ℂ i).opensRange : Set (toricScheme ℂ)) ↔ _
  rw [Scheme.Hom.coe_opensRange, ← hBranchPolynomialChart_range]
  exact hBranchPolynomialChart_evaluation_mem_otherChart_iff j i z

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic cotangent Čech group of the normalization cover agrees
with the Čech group of the analytic cotangent direct image on the toric
vertex cover. -/
def normalizationAnalyticCotangentToricCechDirectImageEquiv :
    ModulePresheafCechHOne normalizationAnalyticCotangentDirectImage.obj toricAnalyticVertexOpen ≃ₗ[ℂ]
      ModulePresheafCechHOne normalizationAnalyticCotangentSheaf.obj normalizationToricAnalyticOpen := by
  have hEq : f.frameHom ∘ toricAnalyticVertexOpen = normalizationToricAnalyticOpen :=
    funext fun i => (normalizationToricAnalyticOpen_eq_vertexPreimage i).symm
  rw [← hEq]
  exact modulePresheafCechHOneChangeOpenLatticeEquiv
    f.frameHom normalizationAnalyticCotangentSheaf.obj toricAnalyticVertexOpen

end

end Uniruledness.AbelianCover
