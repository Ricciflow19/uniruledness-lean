import Uniruledness.AbelianCover.HolomorphicAtlasChange
import Uniruledness.AbelianCover.HermitianLineDeRhamClass
import Uniruledness.AbelianCover.CanonicalCubeProjectionDensity

/-!
# The real curvature class of the canonical cube under changes of atlas
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {M I J L : Type*} [TopologicalSpace M] [Fintype L] [DecidableEq L]

local notation "V" => L → ℂ

/-- The canonical cube change from one coordinate chart to another. -/
def canonicalCubeChartFrameChange (a b : OpenPartialHomeomorph M V) (x : V) : ℂ :=
  ((complexChartTransitionMatrix (a.symm.trans b) x).det⁻¹) ^ 3

private theorem canonicalCubeChartFrameChange_comp
    (a b d : OpenPartialHomeomorph M V) {p : M} (ha : p ∈ a.source) (hb : p ∈ b.source)
    (hAB : DifferentiableAt ℂ (a.symm.trans b) (a p))
    (hBD : DifferentiableAt ℂ (b.symm.trans d) (b p)) :
    canonicalCubeChartFrameChange a d (a p) =
      canonicalCubeChartFrameChange b d (b p) * canonicalCubeChartFrameChange a b (a p) := by
  unfold canonicalCubeChartFrameChange
  rw [complexChartTransitionMatrix_det_cocycle a b d ha hb hAB hBD, mul_inv_rev, mul_pow, mul_comm]

omit [Fintype L] [DecidableEq L] in
private theorem canonicalCubeChartFrameChange_at_source (a b : OpenPartialHomeomorph M V)
    {p : M} (ha : p ∈ a.source) (hb : p ∈ b.source) : a p ∈ (a.symm.trans b).source := by
  change a p ∈ a.target ∧ a.symm (a p) ∈ b.source
  rw [a.left_inv ha]
  exact ⟨a.map_source ha, hb⟩

private theorem canonicalCubeChartFrameChange_analyticAt_ne_zero
    (a b : OpenPartialHomeomorph M V) (x : V) (hx : x ∈ (a.symm.trans b).source)
    (hAB : AnalyticAt ℂ (a.symm.trans b) x)
    (hBA : AnalyticAt ℂ (b.symm.trans a) ((a.symm.trans b) x)) :
    AnalyticAt ℂ (canonicalCubeChartFrameChange a b) x ∧ canonicalCubeChartFrameChange a b x ≠ 0 := by
  have h₀ := complexChartTransitionMatrix_det_ne_zero (a.symm.trans b) x hx
    hAB.differentiableAt hBA.differentiableAt
  exact ⟨((complexChartTransitionMatrix_det_analyticAt hAB).inv h₀).pow 3, pow_ne_zero _ (inv_ne_zero h₀)⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Write the norm of the canonical cube coframe in the source
coordinates using a metric given in the target atlas. -/
def canonicalCubeMetricDensity_change (source : I → OpenPartialHomeomorph M V) (dest : J → OpenPartialHomeomorph M V)
    (pick : M → J) (metric : ChartHermitianLineMetric dest (fun i j => canonicalCubeChartFrameChange (dest i) (dest j)))
    (i : I) (x : V) : ℝ := by
  let j := pick ((source i).symm x)
  let P := (source i).symm.trans (dest j)
  exact metric.density j (P x) * Complex.normSq (canonicalCubeChartFrameChange (source i) (dest j) x)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem canonicalCubeMetricDensity_change_eq_target
    (c : I → OpenPartialHomeomorph M V) (d : J → OpenPartialHomeomorph M V) (s : M → J)
    (hDD : ∀ j k, ∀ x ∈ ((d j).symm.trans (d k)).source, AnalyticAt ℂ ((d j).symm.trans (d k)) x)
    (hCD : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source, AnalyticAt ℂ ((c i).symm.trans (d j)) x)
    (hs : ∀ p, p ∈ (d (s p)).source)
    (m : ChartHermitianLineMetric d (fun i j => canonicalCubeChartFrameChange (d i) (d j))) (i : I) (j : J) (x : V)
    (hx : x ∈ ((c i).symm.trans (d j)).source) :
    canonicalCubeMetricDensity_change c d s m i x =
      m.density j (((c i).symm.trans (d j)) x) * Complex.normSq (canonicalCubeChartFrameChange (c i) (d j) x) := by
  let p := (c i).symm x
  let k := s p
  have hi : p ∈ (c i).source := (c i).map_target hx.1
  have hj : p ∈ (d j).source := hx.2
  have hk : p ∈ (d k).source := hs p
  have hAt : c i p = x := (c i).right_inv hx.1
  have hF := canonicalCubeChartFrameChange_comp (c i) (d k) (d j) hi hk
    (hCD i k _ (canonicalCubeChartFrameChange_at_source (c i) (d k) hi hk)).differentiableAt
    (hDD k j _ (canonicalCubeChartFrameChange_at_source (d k) (d j) hk hj)).differentiableAt
  have hM := m.transition k j p hk hj
  change m.density k (d k p) * Complex.normSq (canonicalCubeChartFrameChange (c i) (d k) x) =
    m.density j (d j p) * Complex.normSq (canonicalCubeChartFrameChange (c i) (d j) x)
  rw [← hAt, hF, hM, map_mul, mul_assoc]

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same Hermitian metric on the canonical cube can be written
in any compatible holomorphic atlas. -/
def canonicalCubeMetric_change (c : I → OpenPartialHomeomorph M V) (d : J → OpenPartialHomeomorph M V) (s : M → J)
    (hCC : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hDD : ∀ i j, ∀ x ∈ ((d i).symm.trans (d j)).source, AnalyticAt ℂ ((d i).symm.trans (d j)) x)
    (hCD : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source, AnalyticAt ℂ ((c i).symm.trans (d j)) x)
    (hDC : ∀ i j, ∀ x ∈ ((d i).symm.trans (c j)).source, AnalyticAt ℂ ((d i).symm.trans (c j)) x)
    (hs : ∀ p, p ∈ (d (s p)).source)
    (m : ChartHermitianLineMetric d (fun i j => canonicalCubeChartFrameChange (d i) (d j))) :
    ChartHermitianLineMetric c (fun i j => canonicalCubeChartFrameChange (c i) (c j)) where
  density := canonicalCubeMetricDensity_change c d s m
  smooth i := by
    intro x hx
    let j := s ((c i).symm x)
    let P := (c i).symm.trans (d j)
    have hp : x ∈ P.source := ⟨hx, hs _⟩
    have hP := hCD i j x hp
    have hInv := hDC j i (P x) (P.map_source hp)
    have hSmooth : ContDiffAt ℝ ∞ (P : V → V) x :=
      (hP.contDiffAt : ContDiffAt ℂ ∞ (P : V → V) x).restrict_scalars ℝ
    have hM : ContDiffAt ℝ ∞ (m.density j ∘ P) x :=
      ((m.smooth j).contDiffAt ((d j).open_target.mem_nhds ((d j).map_source hp.2))).comp x hSmooth
    have hR : ContDiffAt ℝ ∞ (canonicalCubeChartFrameChange (c i) (d j)) x :=
      ((canonicalCubeChartFrameChange_analyticAt_ne_zero (c i) (d j) x hp hP hInv).1.contDiffAt :
        ContDiffAt ℂ ∞ (canonicalCubeChartFrameChange (c i) (d j)) x).restrict_scalars ℝ
    have hRe := Complex.reCLM.contDiff.contDiffAt.comp x hR
    have hIm := Complex.imCLM.contDiff.contDiffAt.comp x hR
    have hNorm : ContDiffAt ℝ ∞ (fun y => Complex.normSq (canonicalCubeChartFrameChange (c i) (d j) y)) x :=
      (hRe.mul hRe).add (hIm.mul hIm)
    have hNear : canonicalCubeMetricDensity_change c d s m i =ᶠ[𝓝 x]
        fun y => m.density j (P y) * Complex.normSq (canonicalCubeChartFrameChange (c i) (d j) y) :=
      (P.open_source.eventually_mem hp).mono fun y hy => canonicalCubeMetricDensity_change_eq_target c d s hDD hCD hs m i j y hy
    exact ((hM.mul hNorm).congr_of_eventuallyEq hNear).contDiffWithinAt
  positive i x hx := by
    let j := s ((c i).symm x)
    let P := (c i).symm.trans (d j)
    have hp : x ∈ P.source := ⟨hx, hs _⟩
    have h₀ := (canonicalCubeChartFrameChange_analyticAt_ne_zero (c i) (d j) x hp
      (hCD i j x hp) (hDC j i (P x) (P.map_source hp))).2
    exact mul_pos (m.positive j (P x) ((d j).map_source hp.2)) (Complex.normSq_pos.mpr h₀)
  transition i j p hi hj := by
    let k := s p
    have hk : p ∈ (d k).source := hs p
    rw [canonicalCubeMetricDensity_change_eq_target c d s hDD hCD hs m i k _ (canonicalCubeChartFrameChange_at_source (c i) (d k) hi hk),
      canonicalCubeMetricDensity_change_eq_target c d s hDD hCD hs m j k _ (canonicalCubeChartFrameChange_at_source (c j) (d k) hj hk)]
    change m.density k (d k ((c i).symm (c i p))) * Complex.normSq (canonicalCubeChartFrameChange (c i) (d k) (c i p)) =
      (m.density k (d k ((c j).symm (c j p))) * Complex.normSq (canonicalCubeChartFrameChange (c j) (d k) (c j p))) *
        Complex.normSq (canonicalCubeChartFrameChange (c i) (c j) (c i p))
    rw [(c i).left_inv hi, (c j).left_inv hj, canonicalCubeChartFrameChange_comp (c i) (c j) (d k) hi hj
      (hCC i j _ (canonicalCubeChartFrameChange_at_source (c i) (c j) hi hj)).differentiableAt
      (hCD j k _ (canonicalCubeChartFrameChange_at_source (c j) (d k) hj hk)).differentiableAt, map_mul, mul_assoc]

private theorem canonicalCubeAtlasFrameChange_analyticAt_ne_zero (a : I → OpenPartialHomeomorph M V)
    (h : ∀ i j, ∀ x ∈ ((a i).symm.trans (a j)).source, AnalyticAt ℂ ((a i).symm.trans (a j)) x)
    (i j : I) (x : V) (hx : x ∈ ((a i).symm.trans (a j)).source) :
    AnalyticAt ℂ (canonicalCubeChartFrameChange (a i) (a j)) x ∧ canonicalCubeChartFrameChange (a i) (a j) x ≠ 0 :=
  canonicalCubeChartFrameChange_analyticAt_ne_zero (a i) (a j) x hx (h i j x hx)
    (h j i (((a i).symm.trans (a j)) x) (((a i).symm.trans (a j)).map_source hx))

/-- The canonical cube curvature represented by a Hermitian metric in a holomorphic atlas. -/
def canonicalCubeChartCurvature (a : I → OpenPartialHomeomorph M V)
    (h : ∀ i j, ∀ x ∈ ((a i).symm.trans (a j)).source, AnalyticAt ℂ ((a i).symm.trans (a j)) x)
    (m : ChartHermitianLineMetric a (fun i j => canonicalCubeChartFrameChange (a i) (a j))) :
    closedChartTwoForms a (holomorphicAtlasDerivative a) :=
  chartHermitianLineMetricCurvature a (holomorphicAtlasDerivative a) (fun i j => canonicalCubeChartFrameChange (a i) (a j)) h
    (fun i j x hx => (h i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (canonicalCubeAtlasFrameChange_analyticAt_ne_zero a h i j x hx).1)
    (fun i j x hx => (canonicalCubeAtlasFrameChange_analyticAt_ne_zero a h i j x hx).2) m

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic canonical cube determines the same real curvature
class in compatible atlases, independent of the metrics used. -/
theorem canonicalCubeCurvatureClass_change (c : I → OpenPartialHomeomorph M V)
    (d : J → OpenPartialHomeomorph M V) (s : M → J)
    (hCC : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hDD : ∀ i j, ∀ x ∈ ((d i).symm.trans (d j)).source, AnalyticAt ℂ ((d i).symm.trans (d j)) x)
    (hCD : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source, AnalyticAt ℂ ((c i).symm.trans (d j)) x)
    (hDC : ∀ i j, ∀ x ∈ ((d i).symm.trans (c j)).source, AnalyticAt ℂ ((d i).symm.trans (c j)) x)
    (hs : ∀ p, p ∈ (d (s p)).source)
    (m : ChartHermitianLineMetric d (fun i j => canonicalCubeChartFrameChange (d i) (d j)))
    (n : ChartHermitianLineMetric c (fun i j => canonicalCubeChartFrameChange (c i) (c j))) :
    atlasDeRhamTwo_change hCC hDD hCD hs (Submodule.Quotient.mk (canonicalCubeChartCurvature d hDD m)) =
      Submodule.Quotient.mk (canonicalCubeChartCurvature c hCC n) := by
  let m' := canonicalCubeMetric_change c d s hCC hDD hCD hDC hs m
  let η := canonicalCubeChartCurvature d hDD m
  let ξ := canonicalCubeChartCurvature c hCC m'
  have hMetric : (Submodule.Quotient.mk ξ : AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) =
      Submodule.Quotient.mk (canonicalCubeChartCurvature c hCC n) :=
    chartHermitianLineMetric_curvatureClass_eq c (holomorphicAtlasDerivative c) (fun i j => canonicalCubeChartFrameChange (c i) (c j)) hCC
      (fun i j x hx => (hCC i j x hx).differentiableAt.hasFDerivAt)
      (fun i j x hx => (canonicalCubeAtlasFrameChange_analyticAt_ne_zero c hCC i j x hx).1)
      (fun i j x hx => (canonicalCubeAtlasFrameChange_analyticAt_ne_zero c hCC i j x hx).2) m' n
  refine Eq.trans ?_ hMetric
  change (Submodule.Quotient.mk (closedChartTwoForms_change hCC hDD hCD hs η) :
    AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) = Submodule.Quotient.mk ξ
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  let j := s ((c i).symm x)
  let P := (c i).symm.trans (d j)
  have hp : x ∈ P.source := ⟨hx, hs _⟩
  have hP := hCD i j x hp
  have hInv := hDC j i (P x) (P.map_source hp)
  obtain ⟨hG, hG₀⟩ := canonicalCubeChartFrameChange_analyticAt_ne_zero (c i) (d j) x hp hP hInv
  have hTarget : P x ∈ (d j).target := (d j).map_source hp.2
  have hSmooth := ((m.smooth j).contDiffAt ((d j).open_target.mem_nhds hTarget)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hNear : m'.density i =ᶠ[𝓝 x]
      fun y => m.density j (P y) * Complex.normSq (canonicalCubeChartFrameChange (c i) (d j) y) :=
    (P.open_source.eventually_mem hp).mono fun y hy => canonicalCubeMetricDensity_change_eq_target c d s hDD hCD hs m i j y hy
  have hEq := hermitianLineCurvature_pullback hP hSmooth (m.positive j (P x) hTarget) hG hG₀ hNear
  change (hermitianLineCurvature (m.density j) (P x)).compContinuousLinearMap (fderiv ℝ (P : V → V) x) -
    hermitianLineCurvature (m'.density i) x = extDeriv (0 : V → V [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hEq, sub_self, chartForm_extDeriv_zero]

end

end Uniruledness.AbelianCover
