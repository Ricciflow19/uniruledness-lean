import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Stokes' formula for compactly supported forms in a coordinate space
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

private theorem integrable_directionalDerivative_of_hasCompactSupport {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (v : E) :
    Integrable (fun x => fderiv ℝ f x v) μ := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hCont : Continuous (fun x => fderiv ℝ f x v) :=
    L.continuous.comp (hf.continuous_fderiv (by norm_num))
  exact hCont.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)

private theorem integral_directionalDerivative_of_hasCompactSupport {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (v : E) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : E => (1 : ℝ)) (g := f) (v := v) (μ := μ)
    (by simp)
    (by simpa only [one_mul] using integrable_directionalDerivative_of_hasCompactSupport (μ := μ) hf hs v)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport (μ := μ) hs)
    (fun _ _ => differentiableAt_const 1)
    (fun x _ => hf.differentiable (by norm_num) x)
  simpa using h

/-- In a real coordinate space, a compactly supported differentiable
form has zero integral of its exterior derivative on every constant frame. -/
theorem integral_extDeriv_apply_of_hasCompactSupport {n : ℕ}
    {form : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hForm : ContDiff ℝ 1 form) (hs : HasCompactSupport form) (v : Fin (n + 1) → E) :
    ∫ x, extDeriv form x v ∂μ = 0 := by
  let f (i : Fin (n + 1)) (x : E) := form x (i.removeNth v)
  have hDiff (i : Fin (n + 1)) : ContDiff ℝ 1 (f i) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).contDiff.comp hForm
  have hSupp (i : Fin (n + 1)) : HasCompactSupport (f i) :=
    hs.comp_left (map_zero (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)))
  have hInt (i : Fin (n + 1)) :
      Integrable (fun x => (Int.cast ((-1 : ℤ) ^ (i : ℕ)) : ℝ) * fderiv ℝ (f i) x (v i)) μ :=
    (integrable_directionalDerivative_of_hasCompactSupport (hDiff i) (hSupp i) (v i)).const_mul _
  simp_rw [extDeriv_apply (hForm.differentiable (by norm_num) _), zsmul_eq_mul]
  change (∫ x, ∑ i : Fin (n + 1), (Int.cast ((-1 : ℤ) ^ (i : ℕ)) : ℝ) * fderiv ℝ (f i) x (v i) ∂μ) = 0
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp_rw [integral_const_mul, integral_directionalDerivative_of_hasCompactSupport (hDiff _) (hSupp _),
    mul_zero, Finset.sum_const_zero]

/-- A compactly supported primitive inside a chart has zero exterior
derivative integral over the chart domain. -/
theorem setIntegral_extDeriv_apply_of_hasCompactSupport {n : ℕ}
    {form : E → E [⋀^Fin n]→L[ℝ] ℝ} {U : Set E}
    (hForm : ContDiff ℝ 1 form) (hs : HasCompactSupport form) (hU : tsupport form ⊆ U)
    (v : Fin (n + 1) → E) :
    ∫ x in U, extDeriv form x v ∂μ = 0 := by
  have hZero (x : E) (hx : x ∉ U) : extDeriv form x v = 0 := by
    have hd : fderiv ℝ form x = 0 := fderiv_of_notMem_tsupport ℝ (fun hx' => hx (hU hx'))
    simp [extDeriv, hd, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  exact integral_extDeriv_apply_of_hasCompactSupport hForm hs v

/-- A form defined on an open chart and supported in a compact subset
of that chart has zero integral of its exterior derivative there. -/
theorem setIntegral_extDeriv_apply_of_compactSubset {n : ℕ}
    {form : E → E [⋀^Fin n]→L[ℝ] ℝ} {U K : Set E}
    (hOpen : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hForm : ContDiffOn ℝ 1 form U) (hZero : ∀ x ∈ U, x ∉ K → form x = 0)
    (v : Fin (n + 1) → E) :
    ∫ x in U, extDeriv form x v ∂μ = 0 := by
  classical
  let localized := U.indicator form
  have hLoc (x : E) (hx : x ∈ U) : localized =ᶠ[𝓝 x] form := by
    filter_upwards [hOpen.eventually_mem hx] with y hy
    exact Set.indicator_of_mem hy _
  have hSupp : Function.support localized ⊆ K := by
    intro x hx
    by_contra hn
    apply hx
    change U.indicator form x = 0
    by_cases hU : x ∈ U
    · rw [Set.indicator_of_mem hU, hZero x hU hn]
    · exact Set.indicator_of_notMem hU _
  have hTop : tsupport localized ⊆ K := closure_minimal hSupp hK.isClosed
  have hCompact : HasCompactSupport localized := hK.of_isClosed_subset isClosed_closure hTop
  have hSmooth : ContDiff ℝ 1 localized := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ U
    · exact (hForm.contDiffAt (hOpen.mem_nhds hx)).congr_of_eventuallyEq (hLoc x hx)
    · have hn : x ∉ K := fun h => hx (hKU h)
      have hNear : localized =ᶠ[𝓝 x] (fun _ : E => (0 : E [⋀^Fin n]→L[ℝ] ℝ)) := by
        filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hn] with y hy
        by_contra h
        exact hy (hSupp h)
      exact contDiffAt_const.congr_of_eventuallyEq hNear
  have hEq : (∫ x in U, extDeriv form x v ∂μ) = ∫ x in U, extDeriv localized x v ∂μ := by
    apply setIntegral_congr_fun hOpen.measurableSet
    intro x hx
    exact congrArg (fun a : E [⋀^Fin (n + 1)]→L[ℝ] ℝ => a v) (hLoc x hx).extDeriv_eq.symm
  rw [hEq]
  exact setIntegral_extDeriv_apply_of_hasCompactSupport hSmooth hCompact (hTop.trans hKU) v

end

end Uniruledness.AbelianCover
