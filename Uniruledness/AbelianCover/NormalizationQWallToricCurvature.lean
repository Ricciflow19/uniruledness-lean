import Uniruledness.AbelianCover.NormalizationCoordinateWallPeriod
import Uniruledness.AbelianCover.NormalizationExceptionalAmbientToricMetric
import Uniruledness.AbelianCover.ToricWallComplexDivisorFrame
import Uniruledness.AbelianCover.WallRealCurvatureArea

/-!
# The toric divisor curvature periods of the lifted Q wall
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter LaurentPolynomial MeasureTheory Metric Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance qWallToricCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (a : Z) := chartAt V a
private abbrev L := normalizationQWallAffineLift
private abbrev p := normalizationOrdinaryToricVertexData
private abbrev m := normalizationOrdinaryToricDivisorMetric
private abbrev I (e : Fin 2) := wallChart 9 e
private abbrev P (e : Fin 2) := wallComplexAffineAxis 9 e
private abbrev g (D : InvariantDivisor) (e : Fin 2) (i : Z) (z : ℂ) :=
  toricComplexDivisorFrameChange D (I e) (p i).vertex (P e z)

private theorem chart_projects (i : Z) (e : Fin 2) (z : ℂ) (hi : L e z ∈ (c i).source) :
    toricComplexVertexMap (I e) (P e z) = toricComplexVertexMap (p i).vertex ((p i).coordinates (c i (L e z))) := by
  have h := (p i).projects (c i (L e z)) ((c i).map_source hi)
  change toricComplexVertexMap (p i).vertex ((p i).coordinates (c i (L e z))) =
    normalizationComplexProjection ((c i).symm (c i (L e z))) at h
  rw [(c i).left_inv hi, normalizationQWallAffineLift_projection] at h
  exact h.symm

private def densityInChart (D : InvariantDivisor) (e : Fin 2) (i : Z) (z : ℂ) : ℝ :=
  (m D).density i (c i (L e z)) * Complex.normSq (g D e i z)

/-- The metric of the toric pullback line in the two algebraic frames along the Q wall. -/
def normalizationQWallToricDensity (D : InvariantDivisor) (e : Fin 2) (z : ℂ) : ℝ :=
  densityInChart D e (L e z) z

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem density_eq_chart (D : InvariantDivisor) (e : Fin 2) (i : Z) (z : ℂ) (hi : L e z ∈ (c i).source) :
    normalizationQWallToricDensity D e z = densityInChart D e i z := by
  let a := L e z
  have ha : L e z ∈ (c a).source := mem_chart_source V a
  have h := toricComplexDivisorFrameChange_cocycle D (I e) (p a).vertex (p i).vertex (P e z)
    ((p a).coordinates (c a (L e z))) ((p i).coordinates (c i (L e z)))
    (chart_projects a e z ha) (chart_projects i e z hi)
  have hMetric := (m D).transition a i (L e z) ha hi
  change (m D).density a (c a (L e z)) = (m D).density i (c i (L e z)) *
    Complex.normSq (toricComplexDivisorFrameChange D (p a).vertex (p i).vertex ((p a).coordinates (c a (L e z)))) at hMetric
  change (m D).density a (c a (L e z)) * Complex.normSq (g D e a z) = _
  rw [hMetric]
  unfold densityInChart
  change _ = (m D).density i (c i (L e z)) * Complex.normSq
    (toricComplexDivisorFrameChange D (I e) (p i).vertex (P e z))
  rw [h, map_mul, mul_assoc]

private theorem local_frame_analyticAt_ne_zero (D : InvariantDivisor)
    (e : Fin 2) (i : Z) (z : ℂ) (hi : L e z ∈ (c i).source) :
    AnalyticAt ℂ (g D e i) z ∧ g D e i z ≠ 0 := by
  obtain ⟨v, hv, _⟩ := toricComplexVertexMap_exists_overlapEvaluation (I e) (p i).vertex (P e z)
    ((p i).coordinates (c i (L e z))) (chart_projects i e z hi)
  obtain ⟨hG, hE⟩ := toricComplexDivisorFrameChange_eq_evaluation D (I e) (p i).vertex (P e z) v hv
  exact ⟨hG.comp ((P e).analyticAt z), fun h =>
    (inv_ne_zero (((divisorUnitCocycle ℂ D).unit (I e) (p i).vertex).isUnit.map v).ne_zero) (hE.symm.trans h)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem density_eventuallyEq_chart (D : InvariantDivisor) (e : Fin 2) (i : Z) (z : ℂ)
    (hi : L e z ∈ (c i).source) :
    normalizationQWallToricDensity D e =ᶠ[𝓝 z] densityInChart D e i := by
  filter_upwards [(L e).continuous.continuousAt.eventually ((c i).open_source.eventually_mem hi)] with w hw
  exact density_eq_chart D e i w hw

private theorem density_pos (D : InvariantDivisor) (e : Fin 2) (z : ℂ) :
    0 < normalizationQWallToricDensity D e z := by
  let i := L e z
  have hi : L e z ∈ (c i).source := mem_chart_source V i
  exact mul_pos ((m D).positive i _ ((c i).map_source hi))
    (Complex.normSq_pos.mpr (local_frame_analyticAt_ne_zero D e i z hi).2)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem density_contDiff (D : InvariantDivisor) (e : Fin 2) :
    ContDiff ℝ 2 (normalizationQWallToricDensity D e) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let i := L e z
  have hi : L e z ∈ (c i).source := mem_chart_source V i
  have hT : ContDiffAt ℝ 2 (c i ∘ L e) z :=
    ((normalizationQWallAffineLift_chart_analyticAt e i z hi).contDiffAt : ContDiffAt ℂ 2 _ _).restrict_scalars ℝ
  have hM := (((m D).smooth i).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
    ((c i).open_target.mem_nhds ((c i).map_source hi))
  have hG : ContDiffAt ℝ 2 (g D e i) z :=
    ((local_frame_analyticAt_ne_zero D e i z hi).1.contDiffAt : ContDiffAt ℂ 2 _ _).restrict_scalars ℝ
  have hr := Complex.reCLM.contDiff.contDiffAt.comp z hG
  have hm := Complex.imCLM.contDiff.contDiffAt.comp z hG
  have hNorm : ContDiffAt ℝ 2 (fun t => Complex.normSq (g D e i t)) z := by
    simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
      using (hr.mul hr).add (hm.mul hm)
  exact ((hM.comp z hT).mul hNorm).congr_of_eventuallyEq (density_eventuallyEq_chart D e i z hi)

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationQWallToricDensity_area (D : InvariantDivisor) (e : Fin 2) (z : ℂ) :
    normalizationWallAreaDensity L (normalizationOrdinaryToricDivisorCurvature D).val e z =
      hermitianLineCurvature (normalizationQWallToricDensity D e) z ![1, Complex.I] := by
  let i := L e z
  let T := c i ∘ L e
  have hi : L e z ∈ (c i).source := mem_chart_source V i
  have hT := normalizationQWallAffineLift_chart_analyticAt e i z hi
  have hM := (((m D).smooth i).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
    ((c i).open_target.mem_nhds ((c i).map_source hi))
  have hg := local_frame_analyticAt_ne_zero D e i z hi
  have h := hermitianLineCurvature_pullback (T := T) hT hM
    ((m D).positive i _ ((c i).map_source hi)) hg.1 hg.2 (density_eventuallyEq_chart D e i z hi)
  exact (congrArg (fun f : ℂ [⋀^Fin 2]→L[ℝ] ℝ => f ![1, Complex.I]) h).symm

private abbrev wallFrameValue (D : InvariantDivisor) (z : ℂ) :=
  complexLaurentValue
    (specStructureModuleIsoUnit ((divisorWallLaurentFrame ℂ D 9 1).symm ≪≫ divisorWallLaurentFrame ℂ D 9 0)) z

private theorem wallFrameValue_ne_zero (D : InvariantDivisor) (z : ℂ) (hz : z ≠ 0) :
    wallFrameValue D z ≠ 0 := by
  unfold wallFrameValue
  rw [divisorWallLaurentFrame_eq_T]
  have hEval (n : ℤ) : complexLaurentValue (LaurentPolynomial.T n) z = z ^ n := by
    simpa only [map_one, one_mul] using complexLaurentValue_monomial (1 : ℂ) n z
  rw [hEval]
  exact zpow_ne_zero _ hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem density_inv (D : InvariantDivisor) (z : ℂ) (hz : z ≠ 0) :
    normalizationQWallToricDensity D 1 z⁻¹ =
      normalizationQWallToricDensity D 0 z * Complex.normSq (wallFrameValue D z) := by
  let a := L 0 z
  have h₀ : L 0 z ∈ (c a).source := mem_chart_source V a
  have hEq : L 0 z = L 1 z⁻¹ := normalizationQWallAffineLift_inv z hz
  have h₁ : L 1 z⁻¹ ∈ (c a).source := hEq ▸ h₀
  let A := (p a).coordinates (c a (L 0 z))
  have hA : toricComplexVertexMap (I 0) (P 0 z) = toricComplexVertexMap (p a).vertex A :=
    chart_projects a 0 z h₀
  have hBase : toricComplexVertexMap (I 0) (P 0 z) = toricComplexVertexMap (I 1) (P 1 z⁻¹) :=
    toricWallAffineParametrization_inv 9 z hz
  have hFrame := toricComplexDivisorFrameChange_cocycle D (I 0) (I 1) (p a).vertex
    (P 0 z) (P 1 z⁻¹) A hBase hA
  change g D 0 a z = g D 1 a z⁻¹ *
    toricComplexDivisorFrameChange D (wallChart 9 0) (wallChart 9 1) (wallComplexAffineAxis 9 0 z) at hFrame
  rw [toricComplexDivisorFrameChange_wall D 9 z hz] at hFrame
  have hG : g D 0 a z * wallFrameValue D z = g D 1 a z⁻¹ := by
    rw [hFrame, mul_assoc, inv_mul_cancel₀ (wallFrameValue_ne_zero D z hz), mul_one]
  rw [density_eq_chart D 1 a z⁻¹ h₁, density_eq_chart D 0 a z h₀]
  unfold densityInChart
  rw [← hEq, ← hG, map_mul, mul_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized period is the algebraic degree on the Q curve. -/
theorem normalizationQWallDeRhamPeriod_toricDivisor (D : InvariantDivisor) :
    -(1 / (4 * Real.pi)) *
      normalizationQWallDeRhamPeriod (normalizationToricDivisorCurvatureClassOrdinary D) =
        (wallLineBundleDegree ℂ (divisorWallAffineFrame ℂ D 9) : ℝ) := by
  let E := divisorWallAffineFrame ℂ D 9
  have hTransition : wallHermitianDensityTransition E
      (normalizationQWallToricDensity D 0) (normalizationQWallToricDensity D 1) := by
    intro z hz
    have hNe : z ≠ 0 := by rintro rfl; simp at hz
    filter_upwards [(isOpen_ne : IsOpen {x : ℂ | x ≠ 0}).eventually_mem hNe] with t ht
    exact density_inv D t ht
  have hDegree := wallHermitianCurvatureIntegral_eq_degree E (density_contDiff D 0) (density_contDiff D 1)
    (density_pos D 0) (density_pos D 1) hTransition
  rw [normalizationToricDivisorCurvatureClassOrdinary_eq_mk]
  change -(1 / (4 * Real.pi)) * (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1,
    normalizationWallAreaDensity L (normalizationOrdinaryToricDivisorCurvature D).val e z) = _
  simp_rw [normalizationQWallToricDensity_area]
  rw [Fin.sum_univ_two]
  exact hDegree

set_option backward.isDefEq.respectTransparency false in
/-- The normalized Q-wall period of the toric background reads out its Q coefficient. -/
theorem normalizationQWallDeRhamPeriod_toricBackground (x y z : ℝ) :
    -(1 / (4 * Real.pi)) * normalizationQWallDeRhamPeriod
      (x • normalizationToricDivisorCurvatureClassOrdinary (boundaryDivisor 2) +
        y • normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨0, 1, 0⟩) +
        z • normalizationToricDivisorCurvatureClassOrdinary (boundaryDivisor 5)) = y := by
  let F := (-(1 / (4 * Real.pi)) : ℝ) • normalizationQWallDeRhamPeriod
  have hQ (D : InvariantDivisor) :
      F (normalizationToricDivisorCurvatureClassOrdinary D) = ((classCoordinates D).y : ℝ) := by
    change -(1 / (4 * Real.pi)) *
      normalizationQWallDeRhamPeriod (normalizationToricDivisorCurvatureClassOrdinary D) = _
    rw [normalizationQWallDeRhamPeriod_toricDivisor, divisorModuleOnWall_degree_pairing,
      wallNumericalClass_eq_curveClass, toricCoordinateWall_Q_degrees]
    simp [Ray.dot]
  change F (x • normalizationToricDivisorCurvatureClassOrdinary (boundaryDivisor 2) +
      y • normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨0, 1, 0⟩) +
      z • normalizationToricDivisorCurvatureClassOrdinary (boundaryDivisor 5)) = _
  rw [F.map_add, F.map_add, F.map_smul, F.map_smul, F.map_smul,
    hQ, hQ, hQ]
  have hP : (classCoordinates (boundaryDivisor 2)).y = 0 := by decide
  have hQ' : (classCoordinates (liftCoordinates ⟨0, 1, 0⟩)).y = 1 := by decide
  have hH : (classCoordinates (boundaryDivisor 5)).y = 0 := by decide
  simp [hP, hQ', hH]

end

end Uniruledness.AbelianCover
