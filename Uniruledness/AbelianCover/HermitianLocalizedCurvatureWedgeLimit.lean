import Uniruledness.AbelianCover.CoordinateOneFormWedge
import Uniruledness.AbelianCover.HermitianLocalizedMetricLimit

/-!
# Weak convergence tested by compactly supported alternating forms
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set ContinuousAlternatingMap
open scoped BigOperators ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A twice continuously differentiable potential has continuous curvature. -/
theorem complexPotentialCurvature_continuous {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (extDeriv (complexPotentialOneForm f)) := by
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  have hC : ContDiff ℝ 1 (complexPotentialCovector f) :=
    contDiffOn_univ.mp (complexPotentialCovector_contDiffOn isOpen_univ hf.contDiffOn)
  have hθ : ContDiff ℝ 1 (complexPotentialOneForm f) := L.contDiff.comp hC
  let A := alternatizeUncurryFinCLM ℝ E ℝ (n := 1)
  exact A.continuous.comp (hθ.continuous_fderiv one_ne_zero)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_curvatureEval {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v w : E) :
    Continuous (fun x => extDeriv (complexPotentialOneForm f) x ![v, w]) :=
  (ContinuousAlternatingMap.apply ℝ E ℝ ![v, w]).continuous.comp (complexPotentialCurvature_continuous hf)

/-- A continuous curvature paired with a compactly supported continuous
test form is integrable in coordinates. -/
theorem integrable_coordinateWedgeTwo_of_hasCompactSupport {n : ℕ} {μ : Measure E} [IsAddHaarMeasure μ]
    {η : E → E [⋀^Fin 2]→L[ℝ] ℝ} {β : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hη : Continuous η) (hβ : Continuous β) (hSupp : HasCompactSupport β)
    (v : Fin (n + 2) → E) :
    Integrable (fun x => coordinateWedgeTwo (η x) (β x) v) μ := by
  have hW := continuousOn_univ.mp (coordinateWedgeTwo_apply_continuousOn hη.continuousOn hβ.continuousOn v)
  apply hW.integrable_of_hasCompactSupport
  apply hSupp.mono
  intro x hx
  by_contra hZ
  apply hx
  have hZero : β x = 0 := Function.notMem_support.mp hZ
  change coordinateWedgeTwo (η x) (β x) v = 0
  rw [hZero]
  change coordinateWedgeTwoLinearRight (η x) 0 v = 0
  rw [_root_.map_zero]
  rfl

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changes of reference metric in a localized curvature form have
vanishing limit when wedged with a smooth compactly supported test form. -/
theorem tendsto_integral_wedge_localizedMetricCurvature_difference
    (μ : Measure E) [IsAddHaarMeasure μ] {m t : E → ℝ} {n : ℕ}
    {β : E → E [⋀^Fin n]→L[ℝ] ℝ}
    (hm : ContDiff ℝ 2 m) (ht : ContDiff ℝ 2 t)
    (hβ : ContDiff ℝ 2 β) (hSupp : HasCompactSupport β)
    (hm₀ : ∀ x, 0 < m x) (ht₀ : ∀ x, 0 ≤ t x)
    {a b : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hM : ∀ᵐ x ∂μ, a ≤ m x ∧ m x ≤ b) (hT : ∀ᵐ x ∂μ, 0 < t x)
    (v : Fin (n + 2) → E) :
    Tendsto (fun δ => ∫ x, coordinateWedgeTwo
      (extDeriv (complexPotentialOneForm (fun z => localizedMetricLogDifference δ (m z) (t z))) x)
      (β x) v ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let f (δ : ℝ) (x : E) := localizedMetricLogDifference δ (m x) (t x)
  let K (δ : ℝ) := extDeriv (complexPotentialOneForm (f δ))
  let L (i j : Fin (n + 1)) := ContinuousAlternatingMap.apply ℝ E ℝ (j.removeNth (i.castSucc.removeNth v))
  let ψ (i j : Fin (n + 1)) (x : E) := (-1 : ℤ) ^ (i.val + j.val) • L i j (β x)
  have hψ (i j : Fin (n + 1)) : ContDiff ℝ 2 (ψ i j) :=
    ((L i j).contDiff.comp hβ).const_smul _
  have hψK (i j : Fin (n + 1)) : HasCompactSupport (ψ i j) := by
    change HasCompactSupport ((fun z : ℝ => (-1 : ℤ) ^ (i.val + j.val) • z) ∘ ((L i j) ∘ β))
    exact (hSupp.comp_left (map_zero (L i j))).comp_left (smul_zero _)
  let term (δ : ℝ) (i j : Fin (n + 1)) (x : E) :=
    ψ i j x * K δ x ![v i.castSucc, v j.succ] -
      ψ i j x * K δ x ![v j.succ, v i.castSucc]
  have hTerm (i j : Fin (n + 1)) :
      Tendsto (fun δ => ∫ x, term δ i j x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let h := tendsto_integral_test_localizedMetricCurvature_difference μ hm ht
      (hψ i j) (hψK i j) hm₀ ht₀ ha ha₁ hb hM hT
    have hD := (h (v i.castSucc) (v j.succ)).sub (h (v j.succ) (v i.castSucc))
    rw [sub_self] at hD
    apply hD.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
    have hf : ContDiff ℝ 2 (f δ) := localizedMetricLogDifference_contDiff hm ht hm₀ ht₀ hδ
    have hInt (u w : E) : Integrable (fun x => ψ i j x * K δ x ![u, w]) μ :=
      ((hψ i j).continuous.mul (continuous_curvatureEval hf u w)).integrable_of_hasCompactSupport (hψK i j).mul_right
    change (∫ x, ψ i j x * K δ x ![v i.castSucc, v j.succ] ∂μ) -
      (∫ x, ψ i j x * K δ x ![v j.succ, v i.castSucc] ∂μ) = ∫ x, term δ i j x ∂μ
    unfold term
    rw [integral_sub (hInt _ _) (hInt _ _)]
  have hSum : Tendsto (fun δ => (2 : ℝ)⁻¹ *
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, ∫ x, term δ i j x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ =>
      tendsto_finsetSum (Finset.Ici i) fun j _ => hTerm i j
    simpa only [Finset.sum_const_zero, mul_zero] using Tendsto.const_mul (2 : ℝ)⁻¹ h
  apply hSum.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
  have hf : ContDiff ℝ 2 (f δ) := localizedMetricLogDifference_contDiff hm ht hm₀ ht₀ hδ
  have hInt (i j : Fin (n + 1)) (u w : E) : Integrable (fun x => ψ i j x * K δ x ![u, w]) μ :=
    ((hψ i j).continuous.mul (continuous_curvatureEval hf u w)).integrable_of_hasCompactSupport (hψK i j).mul_right
  have hI (i j : Fin (n + 1)) : Integrable (term δ i j) μ := (hInt i j _ _).sub (hInt i j _ _)
  have hW (x : E) : coordinateWedgeTwo (K δ x) (β x) v =
      (2 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, term δ i j x := by
    rw [coordinateWedgeTwo_apply_eq_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hEval : L i j (β x) = β x (j.removeNth (i.castSucc.removeNth v)) := rfl
    simp only [term, ψ, hEval, zsmul_eq_mul]
    ring
  change (2 : ℝ)⁻¹ * (∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, ∫ x, term δ i j x ∂μ) =
    ∫ x, coordinateWedgeTwo (K δ x) (β x) v ∂μ
  simp_rw [hW, integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j)]

end

end Uniruledness.AbelianCover
