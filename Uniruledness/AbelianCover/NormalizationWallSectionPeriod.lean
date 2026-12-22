import Uniruledness.AbelianCover.NormalizationWallAffineAreaRefinement
import Uniruledness.AbelianCover.NormalizationWallAffinePeriod
import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization
import Uniruledness.AbelianCover.ToricCoordinateWallBranchValues
import Uniruledness.AbelianCover.WallRealCurvatureArea

/-!
# The period of a Hermitian line with a section of prescribed wall vanishing order
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter LaurentPolynomial MeasureTheory Metric Set
open Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance wallSectionPeriodCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i

variable {I : Type*} (A : I → NormalizationComplexAnalyticChart)
  (hCover : ∀ q : Z, ∃ i, q ∈ (A i).chart.source)
  {g : I → I → V → ℂ}
  (m : ChartHermitianLineMetric (fun i => (A i).chart) g)
  (s : ChartHolomorphicLineSection (fun i => (A i).chart) g)
  (hg : ∀ i j x, x ∈ ((A i).chart.symm.trans (A j).chart).source → AnalyticAt ℂ (g i j) x)
  (hg₀ : ∀ i j x, x ∈ ((A i).chart.symm.trans (A j).chart).source → g i j x ≠ 0)
  (L : Fin 2 → C(ℂ, Z))
  (hL : ∀ e i z, L e z ∈ (c i).source → AnalyticAt ℂ (c i ∘ L e) z)
  (hInv : ∀ z : ℂ, z ≠ 0 → L 0 z = L 1 z⁻¹)
  (n : ℕ) (u : Fin 2 → I → ℂ → ℂ)
  (hu : ∀ e i z, L e z ∈ (A i).chart.source → AnalyticAt ℂ (u e i) z ∧ u e i z ≠ 0)
  (hs : ∀ e i z, L e z ∈ (A i).chart.source →
    s.coefficient i ((A i).chart (L e z)) = z ^ (if e = 0 then n else 0) * u e i z)

private abbrev d (i : I) := (A i).chart

private theorem ambient_transition (i j : I) (x : V) (hx : x ∈ ((d A i).symm.trans (d A j)).source) :
    AnalyticAt ℂ ((d A i).symm.trans (d A j)) x :=
  (A i).transition_analyticAt (A j) x hx.1 hx.2

private def sectionCurvature :
    closedChartTwoForms (d A) (holomorphicAtlasDerivative (d A)) :=
  chartHermitianLineMetricCurvature (d A) (holomorphicAtlasDerivative (d A)) g (ambient_transition A)
    (fun i j x hx => (ambient_transition A i j x hx).differentiableAt.hasFDerivAt) hg hg₀ m

include s hg hL hu hs in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem adjustedCoefficient_transition (e : Fin 2) (i j : I) (z : ℂ)
    (hi : L e z ∈ (d A i).source) (hj : L e z ∈ (d A j).source) :
    u e j z = g i j (d A i (L e z)) * u e i z := by
  have hP (y : ℂ) (hy : y ≠ 0) (hi' : L e y ∈ (d A i).source) (hj' : L e y ∈ (d A j).source) :
      u e j y = g i j (d A i (L e y)) * u e i y := by
    have h := s.transition i j (L e y) hi' hj'
    rw [hs e j y hj', hs e i y hi', mul_left_comm] at h
    exact mul_left_cancel₀ (pow_ne_zero _ hy) h
  by_cases hz : z = 0
  · subst z
    have hAt : d A i (L e 0) ∈ ((d A i).symm.trans (d A j)).source := by
      refine ⟨(d A i).map_source hi, ?_⟩
      change (d A i).symm (d A i (L e 0)) ∈ (d A j).source
      rwa [(d A i).left_inv hi]
    let T : ℂ → V := d A i ∘ L e
    have hT : AnalyticAt ℂ T 0 := normalizationWallAffineParameter_analyticAt_refinedChart (A i) (L e) 0 (hL e) hi
    have hg' : AnalyticAt ℂ (g i j ∘ T) 0 := (hg i j (T 0) hAt).comp hT
    have hCont := hg'.continuousAt.mul (hu e i 0 hi).1.continuousAt
    have hCont' := (hu e j 0 hj).1.continuousAt
    have hLi := (L e).continuous.continuousAt.eventually ((d A i).open_source.eventually_mem hi)
    have hLj := (L e).continuous.continuousAt.eventually ((d A j).open_source.eventually_mem hj)
    have hEq : u e j =ᶠ[𝓝[≠] (0 : ℂ)] fun t => g i j (d A i (L e t)) * u e i t := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hLi, eventually_nhdsWithin_of_eventually_nhds hLj,
        self_mem_nhdsWithin] with t hti htj ht
      exact hP t ht hti htj
    let _ : NeBot (𝓝[≠] (0 : ℂ)) := NormedField.nhdsNE_neBot 0
    exact tendsto_nhds_unique_of_eventuallyEq hCont'.continuousWithinAt.tendsto hCont.continuousWithinAt.tendsto hEq
  · exact hP z hz hi hj

private def localDensity (e : Fin 2) (i : I) (z : ℂ) : ℝ :=
  m.density i (d A i (L e z)) * Complex.normSq (u e i z)

private def wallDensity (e : Fin 2) (z : ℂ) : ℝ :=
  localDensity A m L u e (Classical.choose (hCover (L e z))) z

include s hg hL hu hs in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem density_eq_local (e : Fin 2) (i : I) (z : ℂ) (hi : L e z ∈ (d A i).source) :
    wallDensity A hCover m L u e z = localDensity A m L u e i z := by
  let j := Classical.choose (hCover (L e z))
  have hj : L e z ∈ (d A j).source := Classical.choose_spec (hCover (L e z))
  change localDensity A m L u e j z = _
  unfold localDensity
  have h := m.transition j i (L e z) hj hi
  change m.density j (d A j (L e z)) = m.density i (d A i (L e z)) *
    Complex.normSq (g j i (d A j (L e z))) at h
  rw [h, adjustedCoefficient_transition A s hg L hL n u hu hs e j i z hj hi, map_mul, mul_assoc]

include s hg hL hu hs in
private theorem density_eventuallyEq_local (e : Fin 2) (i : I) (z : ℂ) (hi : L e z ∈ (d A i).source) :
    wallDensity A hCover m L u e =ᶠ[𝓝 z] localDensity A m L u e i := by
  filter_upwards [(L e).continuous.continuousAt.eventually ((d A i).open_source.eventually_mem hi)] with w hw
  exact density_eq_local A hCover m s hg L hL n u hu hs e i w hw

include hu in
private theorem density_positive (e : Fin 2) (z : ℂ) : 0 < wallDensity A hCover m L u e z := by
  let i := Classical.choose (hCover (L e z))
  have hi : L e z ∈ (d A i).source := Classical.choose_spec (hCover (L e z))
  exact mul_pos (m.positive i _ ((d A i).map_source hi)) (Complex.normSq_pos.mpr (hu e i z hi).2)

include s hg hL hu hs in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem density_smooth (e : Fin 2) : ContDiff ℝ 2 (wallDensity A hCover m L u e) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let i := Classical.choose (hCover (L e z))
  have hi : L e z ∈ (d A i).source := Classical.choose_spec (hCover (L e z))
  have hT := normalizationWallAffineParameter_analyticAt_refinedChart (A i) (L e) z (hL e) hi
  have hTR : ContDiffAt ℝ 2 (d A i ∘ L e) z := (hT.contDiffAt : ContDiffAt ℂ 2 _ _).restrict_scalars ℝ
  have hM := ((m.smooth i).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
    ((d A i).open_target.mem_nhds ((d A i).map_source hi))
  have hU : ContDiffAt ℝ 2 (u e i) z := ((hu e i z hi).1.contDiffAt : ContDiffAt ℂ 2 _ _).restrict_scalars ℝ
  have hr := Complex.reCLM.contDiff.contDiffAt.comp z hU
  have hj := Complex.imCLM.contDiff.contDiffAt.comp z hU
  have hN : ContDiffAt ℝ 2 (fun y => Complex.normSq (u e i y)) z := by
    simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
      using (hr.mul hr).add (hj.mul hj)
  exact ((hM.comp z hTR).mul hN).congr_of_eventuallyEq
    (density_eventuallyEq_local A hCover m s hg L hL n u hu hs e i z hi)

include s hg hL hu hs in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem sectionArea_eq_density (e : Fin 2) (z : ℂ) :
    normalizationWallAreaDensity L
      (normalizationClosedTwoForm_toOrdinary A hCover (sectionCurvature A m hg hg₀)).val e z =
      hermitianLineCurvature (wallDensity A hCover m L u e) z ![1, Complex.I] := by
  let i := Classical.choose (hCover (L e z))
  have hi : L e z ∈ (d A i).source := Classical.choose_spec (hCover (L e z))
  rw [normalizationWallAreaDensity_eq_refinedChart A hCover _ L hL e i z hi]
  have hT := normalizationWallAffineParameter_analyticAt_refinedChart (A i) (L e) z (hL e) hi
  have hM := ((m.smooth i).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
    ((d A i).open_target.mem_nhds ((d A i).map_source hi))
  have hU := hu e i z hi
  have hCurv := hermitianLineCurvature_pullback (T := d A i ∘ L e) hT hM
    (m.positive i _ ((d A i).map_source hi)) hU.1 hU.2
    (density_eventuallyEq_local A hCover m s hg L hL n u hu hs e i z hi)
  exact (congrArg (fun θ : ℂ [⋀^Fin 2]→L[ℝ] ℝ => θ ![1, Complex.I]) hCurv).symm

include s hg hL hInv hu hs in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem density_inv (z : ℂ) (hz : z ≠ 0) :
    wallDensity A hCover m L u 1 z⁻¹ =
      wallDensity A hCover m L u 0 z * Complex.normSq (z ^ n) := by
  let i := Classical.choose (hCover (L 0 z))
  have hi : L 0 z ∈ (d A i).source := Classical.choose_spec (hCover (L 0 z))
  have hEq := hInv z hz
  have hj : L 1 z⁻¹ ∈ (d A i).source := hEq ▸ hi
  have h₀ : s.coefficient i (d A i (L 0 z)) = z ^ n * u 0 i z := by
    simpa using hs 0 i z hi
  have h₁ : s.coefficient i (d A i (L 1 z⁻¹)) = u 1 i z⁻¹ := by
    simpa [show (1 : Fin 2) ≠ 0 by decide] using hs 1 i z⁻¹ hj
  rw [← hEq, h₀] at h₁
  rw [density_eq_local A hCover m s hg L hL n u hu hs 0 i z hi,
    density_eq_local A hCover m s hg L hL n u hu hs 1 i z⁻¹ hj]
  unfold localDensity
  rw [← hEq, ← h₁, map_mul]
  ring

include s hg hL hInv hu hs in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized curvature period equals the vanishing order
of a section with its only zero at the first affine origin. -/
theorem normalizationWallDeRhamPeriod_of_section_order :
    let a := (normalizationDeRhamEquiv_refinedAtlas A hCover).symm
      (Submodule.Quotient.mk (sectionCurvature A m hg hg₀))
    (-(1 / (4 * Real.pi)) : ℝ) * normalizationWallDeRhamPeriod L hL hInv a = n := by
  let D := liftCoordinates ⟨0, (n : ℤ), 0⟩
  let E := divisorWallAffineFrame ℂ D 9
  have hDeg : wallLineBundleDegree ℂ E = n := by
    rw [divisorModuleOnWall_degree_pairing, wallNumericalClass_eq_curveClass, toricCoordinateWall_Q_degrees,
      classCoordinates_lift]
    simp [Ray.dot]
  have hExp : (∑ a, D a * (indexedWallRelation 9).coefficient a) = n := by
    rw [← hDeg, divisorModuleOnWall_degree]
    unfold wallCombinationDegree
    simp only [wallBoundaryDegree_eq_coefficient]
  have hTransition : wallHermitianDensityTransition E (wallDensity A hCover m L u 0) (wallDensity A hCover m L u 1) := by
    intro z hz
    have hz' : z ≠ 0 := by rintro rfl; simp at hz
    filter_upwards [(isOpen_ne : IsOpen {w : ℂ | w ≠ 0}).eventually_mem hz'] with t ht
    change wallDensity A hCover m L u 1 t⁻¹ = wallDensity A hCover m L u 0 t *
      Complex.normSq (complexLaurentValue (specStructureModuleIsoUnit
        ((divisorWallLaurentFrame ℂ D 9 1).symm ≪≫ divisorWallLaurentFrame ℂ D 9 0)) t)
    rw [divisorWallLaurentFrame_eq_T, hExp]
    have hEval : complexLaurentValue (LaurentPolynomial.T (n : ℤ)) t = t ^ n := by
      simpa only [map_one, one_mul, zpow_natCast] using complexLaurentValue_monomial (1 : ℂ) (n : ℤ) t
    rw [hEval]
    exact density_inv A hCover m s hg L hL hInv n u hu hs t ht
  have h := wallHermitianCurvatureIntegral_eq_degree E (density_smooth A hCover m s hg L hL n u hu hs 0)
    (density_smooth A hCover m s hg L hL n u hu hs 1) (density_positive A hCover m L u hu 0)
    (density_positive A hCover m L u hu 1) hTransition
  dsimp only
  rw [normalizationDeRhamEquiv_refinedAtlas_symm_mk]
  change -(1 / (4 * Real.pi)) * (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1,
    normalizationWallAreaDensity L (normalizationClosedTwoForm_toOrdinary A hCover
      (sectionCurvature A m hg hg₀)).val e z) = _
  simp_rw [sectionArea_eq_density A hCover m s hg hg₀ L hL n u hu hs]
  rw [Fin.sum_univ_two]
  exact h.trans (by rw [hDeg]; norm_cast)

end

end Uniruledness.AbelianCover
