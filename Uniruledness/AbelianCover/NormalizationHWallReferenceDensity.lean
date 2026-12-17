import Uniruledness.AbelianCover.FermatProjectiveHermitianCurvature
import Uniruledness.AbelianCover.NormalizationHWallParameters
import Uniruledness.AbelianCover.HolomorphicAtlasLineCurvaturePullback

/-!
# Reference metrics in the two H-wall frames of the Fermat component
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff LinearAlgebra.Projectivization Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve

/-- The cubic defining the frame supplies the numerator of the metric,
and the homogeneous projective norm supplies the denominator. -/
def hWallReferenceDensity (e : Fin 2) (q : E) : ℝ :=
  Complex.normSq (hWallFermatHomogeneousPivot e q.val.rep) / fermatHomogeneousNormSq q.val.rep ^ 3

theorem hWallReferenceDensity_pos (e : Fin 2) (q : E) (he : q ∈ hWallFermatParameterDomain e) :
    0 < hWallReferenceDensity e q :=
  div_pos (Complex.normSq_pos.mpr he) (pow_pos (fermatHomogeneousNormSq_pos q.val.rep_ne_zero) _)

theorem hWallReferenceDensity_transition (q : E) (h₀ : q ∈ hWallFermatParameterDomain 0) :
    hWallReferenceDensity 1 q = hWallReferenceDensity 0 q * Complex.normSq (hWallFermatParameter 0 q) := by
  unfold hWallReferenceDensity hWallFermatParameter
  rw [show (1 : Fin 2) - 0 = 1 by decide, Complex.normSq_div]
  have h : Complex.normSq (hWallFermatHomogeneousPivot 0 q.val.rep) ≠ 0 := (Complex.normSq_pos.mpr h₀).ne'
  field_simp [h]

private theorem referenceDensity_normalized (e : Fin 2) (q : E) (j : Fin 3)
    (hj : q.val.rep j ≠ 0) :
    hWallReferenceDensity e q =
      Complex.normSq (hWallFermatHomogeneousPivot e (fermatNormalizedRepresentative j q)) /
        fermatHomogeneousNormSq (fermatNormalizedRepresentative j q) ^ 3 := by
  have hEq : q.val.rep = q.val.rep j • fermatNormalizedRepresentative j q := by
    funext k
    exact (mul_div_cancel₀ _ hj).symm
  unfold hWallReferenceDensity
  conv_lhs =>
    rw [hEq, hWallFermatHomogeneousPivot_smul, fermatHomogeneousNormSq_smul, map_mul, map_pow, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ (Complex.normSq_pos.mpr hj).ne')]

namespace FermatCurveIntegrationAtlas

variable (F : FermatCurveIntegrationAtlas)

private theorem referenceDensity_eventuallyEq (i : F.indices) (e : Fin 2) (x : ℂ)
    (hx : x ∈ (F.chart i).target) :
    let r := fermatNormalizedRepresentative (F.analysisChart i).index ∘ (F.chart i).symm
    hWallReferenceDensity e ∘ (F.chart i).symm =ᶠ[𝓝 x] fun y =>
      F.projectiveDensity i y ^ (3 : ℕ) * Complex.normSq (hWallFermatHomogeneousPivot e (r y)) := by
  let C := F.analysisChart i
  filter_upwards [(F.chart i).open_target.eventually_mem hx] with y hy
  let q := (F.chart i).symm y
  have hj := C.representative_pivot_ne_zero q ((F.chart i).map_target hy)
  change hWallReferenceDensity e q = _
  rw [referenceDensity_normalized e q C.index hj]
  unfold projectiveDensity
  rw [inv_pow, div_eq_mul_inv, mul_comm]
  rfl

theorem referenceDensity_contDiffAt (i : F.indices) (e : Fin 2) (x : ℂ)
    (hx : x ∈ (F.chart i).target) :
    ContDiffAt ℝ ∞ (hWallReferenceDensity e ∘ (F.chart i).symm) x := by
  have hm := (F.projectiveMetric.smooth i).contDiffAt ((F.chart i).open_target.mem_nhds hx)
  have hR := ((F.analysisChart i).normalizedRepresentative_analyticAt x hx).1
  have hg := hWallFermatHomogeneousPivot_analyticAt hR e
  have h := (hm.pow 3).mul
    (normSq_contDiff_comp_of_analyticAt hg)
  exact h.congr_of_eventuallyEq (F.referenceDensity_eventuallyEq i e x hx)

set_option backward.isDefEq.respectTransparency false in
/-- The reference metric in each wall frame has curvature three times
the projective curvature of the Fermat embedding. -/
theorem referenceDensity_curvature (i : F.indices) (e : Fin 2) (x : ℂ)
    (hx : x ∈ (F.chart i).target) (he : (F.chart i).symm x ∈ hWallFermatParameterDomain e) :
    hermitianLineCurvature (hWallReferenceDensity e ∘ (F.chart i).symm) x =
      (3 : ℝ) • F.projectiveCurvature.val i x := by
  let C := F.analysisChart i
  let r := fermatNormalizedRepresentative C.index ∘ (F.chart i).symm
  let a := hWallFermatHomogeneousPivot e ∘ r
  let m (y : ℂ) := F.projectiveDensity i y ^ (3 : ℕ)
  have hR := (C.normalizedRepresentative_analyticAt x hx).1
  have ha : AnalyticAt ℂ a x := hWallFermatHomogeneousPivot_analyticAt hR e
  have hJ := C.representative_pivot_ne_zero ((F.chart i).symm x) ((F.chart i).map_target hx)
  have ha₀ : a x ≠ 0 := (hWallFermatParameterDomain_normalized e _ C.index hJ).mp he
  have hm : ContDiffAt ℝ 2 (F.projectiveDensity i) x :=
    ((F.projectiveMetric.smooth i).contDiffAt ((F.chart i).open_target.mem_nhds hx)).of_le (by simp)
  have hm₀ := F.projectiveDensity_pos i x hx
  have hM : ContDiffAt ℝ 2 m x := hm.pow 3
  have h : (hWallReferenceDensity e ∘ (F.chart i).symm) =ᶠ[𝓝 x] fun y => m (id y) * Complex.normSq (a y) :=
    F.referenceDensity_eventuallyEq i e x hx
  rw [hermitianLineCurvature_pullback analyticAt_id hM (pow_pos hm₀ _) ha ha₀ h, fderiv_id]
  change hermitianLineCurvature m x = (3 : ℝ) • hermitianLineCurvature (F.projectiveDensity i) x
  have H := hermitianLineCurvature_zpow hm hm₀ (3 : ℤ)
  have hPow : (fun y => F.projectiveDensity i y ^ (3 : ℤ)) = m := by
    funext y
    rfl
  rw [hPow, show ((3 : ℤ) : ℝ) = 3 by norm_num] at H
  exact H

end FermatCurveIntegrationAtlas

end

end Uniruledness.AbelianCover
