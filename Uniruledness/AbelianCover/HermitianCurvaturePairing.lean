import Uniruledness.AbelianCover.ConjugatePotentialIntegral
import Uniruledness.AbelianCover.HermitianDeterminantRatioGluing

/-!
# Independence of the Hermitian representative in the curvature pairing
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [Fintype I] [DecidableEq I]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- The conjugate exterior derivative of the logarithmic Hermitian
determinant density in a holomorphic frame. -/
def hermitianLogDeterminantCurvature (H : E → Matrix I I ℂ) :
    E → E [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re))

/-- Two positive Hermitian determinant densities with the same frame
transition factors have zero difference in the integrated curvature
pairing against the indicated wedge power. -/
theorem integral_hermitianLogDeterminantCurvature_difference_wedge_power_eq_zero
    (k : ℕ) (b : Module.Basis (Fin (2 * k + 2)) ℝ E) (H G : M → E → Matrix I I ℂ)
    (ωForm : M → E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ i : M, ContDiffOn ℝ 2 (fun y => (H i y).det.re) (chartAt E i).target)
    (hG : ∀ i : M, ContDiffOn ℝ 2 (fun y => (G i y).det.re) (chartAt E i).target)
    (hHPos : ∀ i : M, ∀ y ∈ (chartAt E i).target, 0 < (H i y).det.re)
    (hGPos : ∀ i : M, ∀ y ∈ (chartAt E i).target, 0 < (G i y).det.re)
    (hChange : ∀ i j : M, ∀ x ∈ (chartAt E i).source, x ∈ (chartAt E j).source →
      ∃ P : Matrix I I ℂ, P.det ≠ 0 ∧
        H i (chartAt E i x) = Pᴴ * H j (chartAt E j x) * P ∧
        G i (chartAt E i x) = Pᴴ * G j (chartAt E j x) * P)
    (hLocal : ∀ i : M, ∀ x ∈ (chartAt E i).target,
      ∃ θ : E → E →L[ℝ] ℝ, ContDiff ℝ ∞ θ ∧
        ωForm i =ᶠ[𝓝 x] extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 (θ y)))
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ContDiffAt ℂ 2 ((chartAt E i).symm.trans (chartAt E j)) x)
    (hForm : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ωForm i x = (ωForm j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ)) :
    ∃ t : Finset M, ∃ p : t → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
      (∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source) ∧
      (∑ i : t, ∫ x in (chartAt E (i : M)).target,
        p i ((chartAt E (i : M)).symm x) *
          coordinateWedgeTwo (hermitianLogDeterminantCurvature (H i) x -
            hermitianLogDeterminantCurvature (G i) x) (coordinateTwoFormPower (ωForm i x) k) b ∂μ) = 0 := by
  let c (i : M) := chartAt E i
  obtain ⟨R, hR, _⟩ := existsUnique_continuousHermitianDeterminantRatio c H G
    (fun x => ⟨x, mem_chart_source E x⟩)
    (fun i => (hH i).continuousOn) (fun i => (hG i).continuousOn) hGPos hChange
  let f (x : M) := Real.log (R x)
  have hRatio (i : M) (y : E) (hy : y ∈ (c i).target) :
      R ((c i).symm y) = (H i y).det.re / (G i y).det.re := by
    have h := hR i ((c i).symm y) ((c i).map_target hy)
    rwa [(c i).right_inv hy] at h
  have hf (i : M) : ContDiffOn ℝ 2 (fun y => f ((c i).symm y)) (c i).target := by
    have h := ((hH i).div (hG i) (fun y hy => (hGPos i y hy).ne')).log
      (fun y hy => div_ne_zero (hHPos i y hy).ne' (hGPos i y hy).ne')
    apply h.congr
    intro y hy
    exact congrArg Real.log (hRatio i y hy)
  obtain ⟨t, p, hpNonneg, hpOne, hpSupp, hZero⟩ :=
    compactHolomorphicChartedSpace_integral_conjugatePotential_wedge_power_eq_zero (μ := μ)
      k b f ωForm hf hLocal hTrans hForm
  refine ⟨t, p, hpNonneg, hpOne, hpSupp, ?_⟩
  rw [← hZero]
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  have hU := (c i).open_target.mem_nhds hx
  have hExact := relativeHermitianCurvature_from_globalRatio (c i) R (H i) (G i) x hx
    (hRatio i) ((hH i).contDiffAt hU) ((hG i).contDiffAt hU) (hHPos i x hx) (hGPos i x hx)
  exact congrArg (fun η : E [⋀^Fin 2]→L[ℝ] ℝ =>
    p i ((c i).symm x) * coordinateWedgeTwo η (coordinateTwoFormPower (ωForm i x) k) b) hExact

/-- The curvature difference also integrates to zero against powers of a
smooth closed two-form, by the local Poincaré lemma. -/
theorem integral_hermitianLogDeterminantCurvature_difference_wedge_power_of_closed_eq_zero
    [HasContDiffBump E] (k : ℕ) (b : Module.Basis (Fin (2 * k + 2)) ℝ E)
    (H G : M → E → Matrix I I ℂ) (ωForm : M → E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hH : ∀ i : M, ContDiffOn ℝ 2 (fun y => (H i y).det.re) (chartAt E i).target)
    (hG : ∀ i : M, ContDiffOn ℝ 2 (fun y => (G i y).det.re) (chartAt E i).target)
    (hHPos : ∀ i : M, ∀ y ∈ (chartAt E i).target, 0 < (H i y).det.re)
    (hGPos : ∀ i : M, ∀ y ∈ (chartAt E i).target, 0 < (G i y).det.re)
    (hChange : ∀ i j : M, ∀ x ∈ (chartAt E i).source, x ∈ (chartAt E j).source →
      ∃ P : Matrix I I ℂ, P.det ≠ 0 ∧
        H i (chartAt E i x) = Pᴴ * H j (chartAt E j x) * P ∧
        G i (chartAt E i x) = Pᴴ * G j (chartAt E j x) * P)
    (hSmooth : ∀ i : M, ContDiffOn ℝ ∞ (ωForm i) (chartAt E i).target)
    (hClosed : ∀ i : M, ∀ x ∈ (chartAt E i).target, extDeriv (ωForm i) x = 0)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ContDiffAt ℂ 2 ((chartAt E i).symm.trans (chartAt E j)) x)
    (hForm : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ωForm i x = (ωForm j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ)) :
    ∃ t : Finset M, ∃ p : t → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
      (∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source) ∧
      (∑ i : t, ∫ x in (chartAt E (i : M)).target,
        p i ((chartAt E (i : M)).symm x) *
          coordinateWedgeTwo (hermitianLogDeterminantCurvature (H i) x -
            hermitianLogDeterminantCurvature (G i) x) (coordinateTwoFormPower (ωForm i x) k) b ∂μ) = 0 :=
  integral_hermitianLogDeterminantCurvature_difference_wedge_power_eq_zero k b H G ωForm
    hH hG hHPos hGPos hChange
    (fun i => exists_smooth_localPrimitive_of_closedTwoForm (chartAt E i).open_target
      (ωForm i) (hSmooth i) (hClosed i)) hTrans hForm

end

end Uniruledness.AbelianCover
