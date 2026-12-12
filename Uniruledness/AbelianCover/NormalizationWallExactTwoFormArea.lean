import Uniruledness.AbelianCover.NormalizationWallKahlerPositivity
import Uniruledness.AbelianCover.WallExactTwoFormArea

/-!
# The exact-form relation on the lifted exceptional wall
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Metric ContinuousAlternatingMap Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationWallExact_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (a : Z) := chartAt V a

private def wallCovector (θ : Z → V → V →L[ℝ] ℝ) (e : Fin 2) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  let L := normalizationExceptionalWallAffineLift e
  let a := L z
  let u := c a ∘ L
  (θ a (u z)).comp (fderiv ℝ u z)

variable (θ : Z → V → V →L[ℝ] ℝ)
  (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (c i).target)
  (hθForm : ∀ i j : Z, ∀ x ∈ ((c i).symm.trans (c j)).source,
    θ i x = (θ j (((c i).symm.trans (c j)) x)).comp
      ((fderiv ℂ ((c i).symm.trans (c j)) x).restrictScalars ℝ))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
include hθForm in
private theorem wallCovector_eq_chart (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (c a).source) :
    let u := c a ∘ normalizationExceptionalWallAffineLift e
    wallCovector θ e z = (θ a (u z)).comp (fderiv ℝ u z) := by
  let L := normalizationExceptionalWallAffineLift e
  let x := L z
  let T := (c x).symm.trans (c a)
  have hx : x ∈ (c x).source := mem_chart_source V x
  have hSource : c x x ∈ T.source := by
    change c x x ∈ (c x).target ∧ (c x).symm (c x x) ∈ (c a).source
    rw [(c x).left_inv hx]
    exact ⟨(c x).map_source hx, hz⟩
  have hT := normalizationComplexPoints_chartTransition_analyticAt x a (c x x) hSource
  have hU := normalizationExceptionalWallAffineLift_chart_analyticAt e x z hx
  have hD := holomorphicCurve_fderiv_chart_transition (c x) (c a) (L := L)
    L.continuous.continuousAt hx hU hT
  have hAt : T (c x x) = c a x := congrArg (c a) ((c x).left_inv hx)
  have hPull := hθForm x a (c x x) hSource
  change θ x (c x x) = (θ a (T (c x x))).comp ((fderiv ℂ T (c x x)).restrictScalars ℝ) at hPull
  rw [hAt] at hPull
  change (θ x (c x x)).comp (fderiv ℝ (c x ∘ L) z) = (θ a (c a x)).comp (fderiv ℝ (c a ∘ L) z)
  rw [hD, hPull, ContinuousLinearMap.comp_assoc]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
include hθ hθForm in
private theorem wallCovector_contDiff (e : Fin 2) : ContDiff ℝ 1 (wallCovector θ e) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let L := normalizationExceptionalWallAffineLift e
  let a := L z
  let u := c a ∘ L
  have hz : L z ∈ (c a).source := mem_chart_source V a
  have hU : AnalyticAt ℂ u z := normalizationExceptionalWallAffineLift_chart_analyticAt e a z hz
  have hUR : ContDiffAt ℝ 2 u z := (hU.contDiffAt : ContDiffAt ℂ 2 u z).restrict_scalars ℝ
  have hD : ContDiffAt ℝ 1 (fderiv ℝ u) z := hUR.fderiv_right (by norm_num)
  have hθAt := (hθ a).contDiffAt ((c a).open_target.mem_nhds ((c a).map_source hz))
  have hLocal := (hθAt.comp z (hUR.of_le (by norm_num))).clm_comp hD
  apply hLocal.congr_of_eventuallyEq
  filter_upwards [L.continuous.continuousAt.eventually ((c a).open_source.eventually_mem hz)] with w hw
  exact wallCovector_eq_chart θ hθForm e a w hw

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
include hθForm in
private theorem wallCovector_inv (z : ℂ) (hz : z ≠ 0) :
    wallCovector θ 0 z = (wallCovector θ 1 z⁻¹).comp (fderiv ℝ (fun w : ℂ => w⁻¹) z) := by
  let L₀ := normalizationExceptionalWallAffineLift 0
  let L₁ := normalizationExceptionalWallAffineLift 1
  let a := L₀ z
  let u := c a ∘ L₀
  let v := c a ∘ L₁
  have hAt : L₀ z = L₁ z⁻¹ := normalizationExceptionalWallAffineLift_inv z hz
  have h₀ : L₀ z ∈ (c a).source := mem_chart_source V a
  have h₁ : L₁ z⁻¹ ∈ (c a).source := by rwa [← hAt]
  have hV : AnalyticAt ℂ v z⁻¹ := normalizationExceptionalWallAffineLift_chart_analyticAt 1 a z⁻¹ h₁
  have hInv : DifferentiableAt ℝ (fun w : ℂ => w⁻¹) z := (hasFDerivAt_inv hz).differentiableAt.restrictScalars ℝ
  have hNear : u =ᶠ[𝓝 z] v ∘ (fun w : ℂ => w⁻¹) := by
    filter_upwards [(isOpen_ne : IsOpen {w : ℂ | w ≠ 0}).eventually_mem hz] with w hw
    exact congrArg (c a) (normalizationExceptionalWallAffineLift_inv w hw)
  have hD : fderiv ℝ u z = (fderiv ℝ v z⁻¹).comp (fderiv ℝ (fun w : ℂ => w⁻¹) z) :=
    (hNear.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp z (hV.differentiableAt.restrictScalars ℝ) hInv)
  rw [wallCovector_eq_chart θ hθForm 0 a z h₀, wallCovector_eq_chart θ hθForm 1 a z⁻¹ h₁]
  change (θ a (c a (L₀ z))).comp (fderiv ℝ u z) =
    ((θ a (c a (L₁ z⁻¹))).comp (fderiv ℝ v z⁻¹)).comp (fderiv ℝ (fun w : ℂ => w⁻¹) z)
  rw [hAt, hD, ContinuousLinearMap.comp_assoc]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
include hθ hθForm in
private theorem wallCovector_extDeriv (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (c a).source) :
    let u := c a ∘ normalizationExceptionalWallAffineLift e
    extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (wallCovector θ e w)) z =
      (extDeriv (fun y => ofSubsingleton ℝ V ℝ (0 : Fin 1) (θ a y)) (u z)).compContinuousLinearMap (fderiv ℝ u z) := by
  let L := normalizationExceptionalWallAffineLift e
  let u := c a ∘ L
  let Θ (x : V) := ofSubsingleton ℝ V ℝ (0 : Fin 1) (θ a x)
  have hU : AnalyticAt ℂ u z := normalizationExceptionalWallAffineLift_chart_analyticAt e a z hz
  have hUR : ContDiffAt ℝ (minSmoothness ℝ 2) u z := hU.contDiffAt.restrict_scalars ℝ
  have hθAt := (hθ a).contDiffAt ((c a).open_target.mem_nhds ((c a).map_source hz))
  let F := (ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  have hΘ : DifferentiableAt ℝ Θ (u z) := F.differentiableAt.comp (u z) (hθAt.differentiableAt (by norm_num))
  have hNear : (fun w => ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (wallCovector θ e w)) =ᶠ[𝓝 z]
      fun w => (Θ (u w)).compContinuousLinearMap (fderiv ℝ u w) := by
    filter_upwards [L.continuous.continuousAt.eventually ((c a).open_source.eventually_mem hz)] with w hw
    rw [wallCovector_eq_chart θ hθForm e a w hw] <;> rfl
  rw [hNear.extDeriv_eq]
  exact extDeriv_pullback hΘ hUR le_rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
include hθ hθForm in
/-- Two real two-forms differing by a global exact term give the same
area pairing on the actual exceptional wall sphere. -/
theorem normalizationExceptionalWallAreaIntegral_eq_of_exact_difference
    (η ξ : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hCont : ∀ σ ∈ ({η, ξ} : Set (Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)),
      ∀ i, ContinuousOn (σ i) (c i).target)
    (hForm : ∀ σ ∈ ({η, ξ} : Set (Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)),
      ∀ i j : Z, ∀ x ∈ ((c i).symm.trans (c j)).source,
        σ i x = (σ j (((c i).symm.trans (c j)) x)).compContinuousLinearMap
          ((fderiv ℂ ((c i).symm.trans (c j)) x).restrictScalars ℝ))
    (hExact : ∀ i x, x ∈ (c i).target → η i x - ξ i x = extDeriv (fun y => ofSubsingleton ℝ V ℝ (0 : Fin 1) (θ i y)) x) :
    (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity η e z) =
      ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity ξ e z := by
  have hInt (σ) (hσ : σ ∈ ({η, ξ} : Set (Z → V → V [⋀^Fin 2]→L[ℝ] ℝ))) (e : Fin 2) :
      IntegrableOn (normalizationExceptionalWallAreaDensity σ e) (ball (0 : ℂ) 1) := by
    have hC := normalizationExceptionalWallAreaDensity_continuous σ (hCont σ hσ) (hForm σ hσ) e
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have hPoint (e : Fin 2) (z : ℂ) :
      normalizationExceptionalWallAreaDensity η e z - normalizationExceptionalWallAreaDensity ξ e z =
        extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (wallCovector θ e w)) z ![1, Complex.I] := by
    let L := normalizationExceptionalWallAffineLift e
    let a := L z
    let u := c a ∘ L
    have hz : L z ∈ (c a).source := mem_chart_source V a
    rw [normalizationExceptionalWallAreaDensity_eq_chart η (hForm η (by simp)) e a z hz,
      normalizationExceptionalWallAreaDensity_eq_chart ξ (hForm ξ (by simp)) e a z hz,
      wallCovector_extDeriv θ hθ hθForm e a z hz]
    let P : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
      compContinuousLinearMapₗ (fderiv ℝ u z)
    change P (η a (u z)) ![1, Complex.I] - P (ξ a (u z)) ![1, Complex.I] = _
    rw [← ContinuousAlternatingMap.sub_apply, ← P.map_sub, hExact a (u z) ((c a).map_source hz)] <;> rfl
  have hDisk (e : Fin 2) :
      (∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity η e z) -
        (∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity ξ e z) =
      ∫ z in ball (0 : ℂ) 1, extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (wallCovector θ e w)) z ![1, Complex.I] := by
    rw [← integral_sub (hInt η (by simp) e) (hInt ξ (by simp) e)]
    exact setIntegral_congr_fun measurableSet_ball (fun z _ => hPoint e z)
  have hZero := wall_unitDisks_integral_extDeriv_sum_eq_zero (wallCovector_contDiff θ hθ hθForm 0)
    (wallCovector_contDiff θ hθ hθForm 1) (fun z hz => wallCovector_inv θ hθForm z (by rintro rfl; simpa using hz))
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  linarith [hDisk 0, hDisk 1]

end

end Uniruledness.AbelianCover
