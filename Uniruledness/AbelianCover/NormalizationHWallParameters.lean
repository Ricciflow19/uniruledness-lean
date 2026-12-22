import Uniruledness.AbelianCover.FermatTranslationHomogeneousCoordinates
import Uniruledness.AbelianCover.NormalizationHWallFermatCurve

/-!
# Homogeneous cubics for the projection to the H wall
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev V := Fin 3 → ℂ

/-- The two cubics defining the base parameter, ordered by the chart
in which they are the nonvanishing denominator. -/
def hWallFermatHomogeneousPivot (e : Fin 2) (r : V) : ℂ :=
  let v := hWallFermatRadicalLinearMap r
  if e = 0 then v 2 ^ 3 - v 0 ^ 3 else v 0 ^ 3

theorem hWallFermatHomogeneousPivot_smul (e : Fin 2) (k : ℂ) (r : V) :
    hWallFermatHomogeneousPivot e (k • r) = k ^ 3 * hWallFermatHomogeneousPivot e r := by
  unfold hWallFermatHomogeneousPivot
  rw [map_smul]
  fin_cases e <;> simp [Pi.smul_apply, smul_eq_mul, mul_pow, mul_sub]

theorem hWallFermatHomogeneousPivot_analyticAt {r : ℂ → V} {z : ℂ}
    (h : AnalyticAt ℂ r z) (e : Fin 2) :
    AnalyticAt ℂ (hWallFermatHomogeneousPivot e ∘ r) z := by
  have hAt (j : Fin 3) : AnalyticAt ℂ (fun w => r w j) z :=
    AnalyticAt.comp (f := r) (g := (ContinuousLinearMap.proj j : V →L[ℂ] ℂ))
      ((ContinuousLinearMap.proj j : V →L[ℂ] ℂ).analyticAt (r z)) h
  have h0 : AnalyticAt ℂ (fun w => hWallFermatRadicalLinearMap (r w) 0) z :=
    (hAt 0).div_const
  have h2 : AnalyticAt ℂ (fun w => hWallFermatRadicalLinearMap (r w) 2) z :=
    (hAt 1).div_const
  fin_cases e
  · exact (h2.pow 3).sub (h0.pow 3)
  · exact h0.pow 3

/-- The inverse images of the two wall parameter domains on the Fermat component. -/
def hWallFermatParameterDomain (e : Fin 2) : Set E :=
  {q | hWallFermatHomogeneousPivot e q.val.rep ≠ 0}

/-- The holomorphic wall parameter on the corresponding domain. -/
def hWallFermatParameter (e : Fin 2) (q : E) : ℂ :=
  hWallFermatHomogeneousPivot (1 - e) q.val.rep / hWallFermatHomogeneousPivot e q.val.rep

theorem hWallFermatParameter_inv (q : E) :
    hWallFermatParameter 1 q = (hWallFermatParameter 0 q)⁻¹ := by
  unfold hWallFermatParameter
  rw [inv_div]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem hWallFermatParameterDomain_cover (q : E) :
    q ∈ hWallFermatParameterDomain 0 ∨ q ∈ hWallFermatParameterDomain 1 := by
  exact hWallFermatLift_has_parameterDomain q

set_option backward.isDefEq.respectTransparency false in
theorem hWallFermatLift_projection (e : Fin 2) (q : E) (hq : q ∈ hWallFermatParameterDomain e) :
    normalizationComplexProjection (hWallFermatLift q) =
      toricWallAffineParametrization 3 e (hWallFermatParameter e q) := by
  fin_cases e
  · rw [hWallFermatLift_eq_left q hq]
    rfl
  · rw [hWallFermatLift_eq_right q hq]
    rfl

theorem hWallFermatParameter_normalized (e : Fin 2) (q : E) (j : Fin 3) (hj : q.val.rep j ≠ 0) :
    hWallFermatParameter e q =
      hWallFermatHomogeneousPivot (1 - e) (fermatNormalizedRepresentative j q) /
        hWallFermatHomogeneousPivot e (fermatNormalizedRepresentative j q) := by
  have hEq : q.val.rep = q.val.rep j • fermatNormalizedRepresentative j q := by
    funext k
    exact (mul_div_cancel₀ _ hj).symm
  unfold hWallFermatParameter
  conv_lhs => rw [hEq, hWallFermatHomogeneousPivot_smul, hWallFermatHomogeneousPivot_smul]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hj)]

theorem hWallFermatParameterDomain_normalized (e : Fin 2) (q : E) (j : Fin 3) (hj : q.val.rep j ≠ 0) :
    q ∈ hWallFermatParameterDomain e ↔
      hWallFermatHomogeneousPivot e (fermatNormalizedRepresentative j q) ≠ 0 := by
  have hh : q.val.rep = q.val.rep j • fermatNormalizedRepresentative j q := by
    funext k
    exact (mul_div_cancel₀ _ hj).symm
  change (hWallFermatHomogeneousPivot e q.val.rep ≠ 0) ↔ _
  conv_lhs => rw [hh, hWallFermatHomogeneousPivot_smul]
  exact mul_ne_zero_iff.trans (and_iff_right (pow_ne_zero _ hj))

/-- The local parameter domain is open in every translation chart, and
the parameter is holomorphic on that domain. -/
theorem hWallFermatParameter_analyticAt (C : FermatProjectiveTranslationChart)
    (z : ℂ) (hz : z ∈ C.chart.target) (e : Fin 2) (h : C.chart.symm z ∈ hWallFermatParameterDomain e) :
    (∀ᶠ w in 𝓝 z, C.chart.symm w ∈ hWallFermatParameterDomain e) ∧
      AnalyticAt ℂ (hWallFermatParameter e ∘ C.chart.symm) z := by
  let r := fermatNormalizedRepresentative C.index ∘ C.chart.symm
  have hr := (C.normalizedRepresentative_analyticAt z hz).1
  have hD := hWallFermatHomogeneousPivot_analyticAt hr e
  have hN := hWallFermatHomogeneousPivot_analyticAt hr (1 - e)
  have hRep (w : ℂ) (hw : w ∈ C.chart.target) :=
    C.representative_pivot_ne_zero (C.chart.symm w) (C.chart.map_target hw)
  have hD₀ : hWallFermatHomogeneousPivot e (r z) ≠ 0 :=
    (hWallFermatParameterDomain_normalized e _ C.index (hRep z hz)).mp h
  refine ⟨?_, ?_⟩
  · have hNear := hD.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hD₀)
    filter_upwards [hNear, C.chart.open_target.eventually_mem hz] with w hw hwT
    exact (hWallFermatParameterDomain_normalized e _ C.index (hRep w hwT)).mpr hw
  · apply (hN.div hD hD₀).congr
    filter_upwards [C.chart.open_target.eventually_mem hz] with w hw
    exact (hWallFermatParameter_normalized e _ C.index (hRep w hw)).symm

end

end Uniruledness.AbelianCover
