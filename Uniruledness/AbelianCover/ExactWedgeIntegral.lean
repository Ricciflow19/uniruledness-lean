import Uniruledness.AbelianCover.CompactHolomorphicStokes
import Uniruledness.AbelianCover.CoordinateOneFormWedge

/-!
# The integral of an exact two-form wedged with a closed form
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

section FiniteAtlas

variable {M E ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- The integral of an exact two-form wedged with a closed form vanishes
in any finite smooth subordinate chart partition. -/
theorem finiteHolomorphicAtlas_integral_exact_wedge_closed {n : ℕ}
    (b : Module.Basis (Fin (n + 2)) ℝ E) (c : ι → OpenPartialHomeomorph M E)
    (A : ι → ι → E → E →L[ℂ] E) (p : ι → M → ℝ)
    (θ : ι → E → E →L[ℝ] ℝ) (β : ι → E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
    (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
    (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (c i).target)
    (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (c i).target)
    (hClosed : ∀ i x, x ∈ (c i).target → extDeriv (β i) x = 0)
    (hTrans : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      ContDiffAt ℂ 2 ((c i).symm.trans (c j)) x)
    (hDeriv : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hθForm : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      θ i x = (θ j (((c i).symm.trans (c j)) x)).comp ((A i j x).restrictScalars ℝ))
    (hβForm : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      β i x = (β j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ)) :
    (∑ i, ∫ x in (c i).target, p i ((c i).symm x) * coordinateWedgeTwo
      (extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 (θ i y)) x) (β i x) b ∂μ) = 0 := by
  let η (i : ι) (x : E) := coordinateWedgeOne (θ i x) (β i x)
  have hCompat (i j : ι) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      η i x = (η j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) := by
    dsimp only [η]
    rw [hθForm i j x hx, hβForm i j x hx, coordinateWedgeOne_pullback]
  have hZero := finiteHolomorphicAtlas_integral_extDeriv_eq_zero (μ := μ) b c A p η hpOne hpSupp hpSmooth
    (fun i => coordinateWedgeOne_contDiffOn (hθ i) (hβ i)) hTrans hDeriv hCompat
  rw [← hZero]
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  have hU := (c i).open_target.mem_nhds hx
  have hExact := extDeriv_coordinateWedgeOne_of_closed (θ i) (β i) x
    ((hθ i).contDiffAt hU |>.differentiableAt (by norm_num))
    ((hβ i).contDiffAt hU |>.differentiableAt (by norm_num)) (hClosed i x hx)
  exact congrArg (fun h : E [⋀^Fin (n + 2)]→L[ℝ] ℝ => p i ((c i).symm x) * h b) hExact.symm

end FiniteAtlas

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- On a compact holomorphic manifold, an exact two-form has zero
integrated pairing with a compatible closed smooth form of
complementary degree. -/
theorem compactHolomorphicChartedSpace_integral_exact_wedge_closed_smoothPartition {n : ℕ}
    (b : Module.Basis (Fin (n + 2)) ℝ E)
    (θ : M → E → E →L[ℝ] ℝ) (β : M → E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (chartAt E i).target)
    (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (chartAt E i).target)
    (hClosed : ∀ i, ∀ x ∈ (chartAt E i).target, extDeriv (β i) x = 0)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ContDiffAt ℂ 2 ((chartAt E i).symm.trans (chartAt E j)) x)
    (hθForm : ∀ i j, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      θ i x = (θ j (((chartAt E i).symm.trans (chartAt E j)) x)).comp
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ))
    (hβForm : ∀ i j, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      β i x = (β j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ)) :
    ∃ t : Finset M, ∃ p : t → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
      (∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source) ∧
      (∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt E (i : M)).symm x))
        (chartAt E (i : M)).target) ∧
      (∑ i : t, ∫ x in (chartAt E (i : M)).target,
        p i ((chartAt E (i : M)).symm x) *
          coordinateWedgeTwo
            (extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 (θ i y)) x)
            (β i x) b ∂μ) = 0 := by
  let η (i : M) (x : E) := coordinateWedgeOne (θ i x) (β i x)
  have hCompat (i j : M) (x : E) (hx : x ∈ ((chartAt E i).symm.trans (chartAt E j)).source) :
      η i x = (η j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ) := by
    dsimp only [η]
    rw [hθForm i j x hx, hβForm i j x hx, coordinateWedgeOne_pullback]
  obtain ⟨t, p, hpNonneg, hpOne, hpSupp, hpSmooth, hZero⟩ :=
    compactHolomorphicChartedSpace_stokes_smoothPartition (μ := μ) b η
      (fun i => coordinateWedgeOne_contDiffOn (hθ i) (hβ i)) hTrans hCompat
  refine ⟨t, p, hpNonneg, hpOne, hpSupp, hpSmooth, ?_⟩
  rw [← hZero]
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (chartAt E (i : M)).open_target.measurableSet
  intro x hx
  have hU := (chartAt E (i : M)).open_target.mem_nhds hx
  have hExact := extDeriv_coordinateWedgeOne_of_closed (θ i) (β i) x
    ((hθ i).differentiableOn (by norm_num) x hx |>.differentiableAt hU)
    ((hβ i).differentiableOn (by norm_num) x hx |>.differentiableAt hU)
    (hClosed i x hx)
  exact congrArg (fun h : E [⋀^Fin (n + 2)]→L[ℝ] ℝ =>
    p i ((chartAt E (i : M)).symm x) * h b) hExact.symm

/-- On a compact holomorphic manifold, an exact two-form has zero
integrated pairing with a compatible closed smooth form of
complementary degree. -/
theorem compactHolomorphicChartedSpace_integral_exact_wedge_closed {n : ℕ}
    (b : Module.Basis (Fin (n + 2)) ℝ E)
    (θ : M → E → E →L[ℝ] ℝ) (β : M → E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (chartAt E i).target)
    (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (chartAt E i).target)
    (hClosed : ∀ i, ∀ x ∈ (chartAt E i).target, extDeriv (β i) x = 0)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ContDiffAt ℂ 2 ((chartAt E i).symm.trans (chartAt E j)) x)
    (hθForm : ∀ i j, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      θ i x = (θ j (((chartAt E i).symm.trans (chartAt E j)) x)).comp
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ))
    (hβForm : ∀ i j, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      β i x = (β j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ)) :
    ∃ t : Finset M, ∃ p : t → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
      (∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source) ∧
      (∑ i : t, ∫ x in (chartAt E (i : M)).target,
        p i ((chartAt E (i : M)).symm x) *
          coordinateWedgeTwo
            (extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 (θ i y)) x)
            (β i x) b ∂μ) = 0 := by
  obtain ⟨t, p, hpNonneg, hpOne, hpSupp, _, hZero⟩ :=
    compactHolomorphicChartedSpace_integral_exact_wedge_closed_smoothPartition (μ := μ) b θ β hθ hβ hClosed hTrans hθForm hβForm
  exact ⟨t, p, hpNonneg, hpOne, hpSupp, hZero⟩

end

end Uniruledness.AbelianCover
