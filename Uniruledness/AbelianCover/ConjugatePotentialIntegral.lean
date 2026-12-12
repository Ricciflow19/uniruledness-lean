import Uniruledness.AbelianCover.AnalyticComplexPotential
import Uniruledness.AbelianCover.ClosedCoordinateTwoFormPowers
import Uniruledness.AbelianCover.ExactWedgeIntegral

/-!
# Global integrals of conjugate potential curvature
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- The integrated pairing of the curvature of a global conjugate
potential with a wedge power of a locally exact two-form is zero. -/
theorem compactHolomorphicChartedSpace_integral_conjugatePotential_wedge_power_eq_zero_smoothPartition
    (k : ℕ) (b : Module.Basis (Fin (2 * k + 2)) ℝ E) (f : M → ℝ)
    (ωForm : M → E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hf : ∀ i : M, ContDiffOn ℝ 2 (fun x => f ((chartAt E i).symm x)) (chartAt E i).target)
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
      (∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt E (i : M)).symm x))
        (chartAt E (i : M)).target) ∧
      (∑ i : t, ∫ x in (chartAt E (i : M)).target,
        p i ((chartAt E (i : M)).symm x) *
          coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => f ((chartAt E (i : M)).symm y))) x)
            (coordinateTwoFormPower (ωForm i x) k) b ∂μ) = 0 := by
  let c (i : M) := chartAt E i
  let θ (i : M) := complexPotentialCovector (fun x => f ((c i).symm x))
  let β (i : M) (x : E) := coordinateTwoFormPower (ωForm i x) k
  have hθ (i : M) : ContDiffOn ℝ 1 (θ i) (c i).target :=
    complexPotentialCovector_contDiffOn (c i).open_target (hf i)
  have hβ (i : M) := coordinateTwoFormPower_smooth_closed (c i).open_target (ωForm i) (hLocal i) k
  have hθForm (i j : M) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      θ i x = (θ j (((c i).symm.trans (c j)) x)).comp
        ((fderiv ℂ ((c i).symm.trans (c j)) x).restrictScalars ℝ) := by
    let T := (c i).symm.trans (c j)
    let g := fun y => f ((c j).symm y)
    have hEq : (fun y => f ((c i).symm y)) =ᶠ[𝓝 x] g ∘ T := by
      filter_upwards [T.open_source.eventually_mem hx] with y hy
      have hSame : (c j).symm (T y) = (c i).symm y := (c j).left_inv hy.2
      exact (congrArg f hSame).symm
    have hIn : T x ∈ (c j).target := (T.map_source hx).1
    have hg : DifferentiableAt ℝ g (T x) :=
      (hf j).differentiableOn (by norm_num) _ hIn |>.differentiableAt ((c j).open_target.mem_nhds hIn)
    have hT : DifferentiableAt ℂ T x := (hTrans i j x hx).differentiableAt (by norm_num)
    change complexPotentialCovector (fun y => f ((c i).symm y)) x =
      (complexPotentialCovector g (T x)).comp ((fderiv ℂ T x).restrictScalars ℝ)
    rw [complexPotentialCovector_congr hEq, complexPotentialCovector_comp_of_holomorphic hg hT,
      (hT.hasFDerivAt.restrictScalars ℝ).fderiv]
  have hβForm (i j : M) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      β i x = (β j (((c i).symm.trans (c j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((c i).symm.trans (c j)) x).restrictScalars ℝ) := by
    dsimp only [β]
    rw [hForm i j x hx, coordinateTwoFormPower_pullback]
  have h := compactHolomorphicChartedSpace_integral_exact_wedge_closed_smoothPartition (μ := μ) b θ β
    hθ (fun i => (hβ i).1.of_le (by simp)) (fun i => (hβ i).2) hTrans hθForm hβForm
  simpa only [θ, β, c, complexPotentialCovector_to_oneForm] using h

/-- The integrated pairing of the curvature of a global conjugate
potential with a wedge power of a locally exact two-form is zero. -/
theorem compactHolomorphicChartedSpace_integral_conjugatePotential_wedge_power_eq_zero
    (k : ℕ) (b : Module.Basis (Fin (2 * k + 2)) ℝ E) (f : M → ℝ)
    (ωForm : M → E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hf : ∀ i : M, ContDiffOn ℝ 2 (fun x => f ((chartAt E i).symm x)) (chartAt E i).target)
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
          coordinateWedgeTwo (extDeriv (complexPotentialOneForm (fun y => f ((chartAt E (i : M)).symm y))) x)
            (coordinateTwoFormPower (ωForm i x) k) b ∂μ) = 0 := by
  obtain ⟨t, p, hpNonneg, hpOne, hpSupp, _, hZero⟩ :=
    compactHolomorphicChartedSpace_integral_conjugatePotential_wedge_power_eq_zero_smoothPartition (μ := μ)
      k b f ωForm hf hLocal hTrans hForm
  exact ⟨t, p, hpNonneg, hpOne, hpSupp, hZero⟩

end

end Uniruledness.AbelianCover
