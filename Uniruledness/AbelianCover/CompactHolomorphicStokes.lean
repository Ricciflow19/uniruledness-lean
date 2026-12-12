import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.HolomorphicAtlasStokes

/-!
# Stokes' theorem on a compact charted manifold
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- A compatible form on a compact holomorphic manifold admits a
finite smooth chart partition for which the integral of its exterior
derivative vanishes. -/
theorem compactHolomorphicChartedSpace_stokes_smoothPartition {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℝ E) (form : M → E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hSmooth : ∀ i, ContDiffOn ℝ 1 (form i) (chartAt E i).target)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ContDiffAt ℂ 2 ((chartAt E i).symm.trans (chartAt E j)) x)
    (hForm : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      form i x = (form j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ)) :
    ∃ t : Finset M, ∃ p : t → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
      (∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source) ∧
      (∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt E (i : M)).symm x))
        (chartAt E (i : M)).target) ∧
      (∑ i : t, ∫ x in (chartAt E (i : M)).target,
        p i ((chartAt E (i : M)).symm x) * extDeriv (form i) x b ∂μ) = 0 := by
  classical
  have hCover : (univ : Set M) ⊆ ⋃ i : M, (chartAt E i).source :=
    fun y _ => mem_iUnion_of_mem y (mem_chart_source E y)
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover (fun i : M => (chartAt E i).source)
      (fun i => (chartAt E i).open_source) hCover
  let c (i : t) := chartAt E (i : M)
  have hCover' : (univ : Set M) ⊆ ⋃ i : t, (c i).source := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hy)
    obtain ⟨hit, hiy⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, hit⟩ hiy
  have hAtlas (i : t) : c i ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (i : M)
  obtain ⟨p, hpNonneg, hpOne, hpSupp, hpSmooth⟩ := exists_finite_smooth_chart_partition c hAtlas hCover'
  refine ⟨t, p, hpNonneg, hpOne, hpSupp, hpSmooth, ?_⟩
  let A (i j : t) (x : E) := fderiv ℂ ((c i).symm.trans (c j)) x
  exact finiteHolomorphicAtlas_integral_extDeriv_eq_zero b c A p (fun i => form i)
    hpOne hpSupp hpSmooth (fun i => hSmooth i)
    (fun i j x hx => hTrans i j x hx)
    (fun i j x hx => ((hTrans i j x hx).differentiableAt (by norm_num)).hasFDerivAt)
    (fun i j x hx => hForm i j x hx)

/-- A compatible form on a compact holomorphic manifold admits a
finite smooth chart partition for which the integral of its exterior
derivative vanishes. -/
theorem compactHolomorphicChartedSpace_stokes {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℝ E) (form : M → E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hSmooth : ∀ i, ContDiffOn ℝ 1 (form i) (chartAt E i).target)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      ContDiffAt ℂ 2 ((chartAt E i).symm.trans (chartAt E j)) x)
    (hForm : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      form i x = (form j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ)) :
    ∃ t : Finset M, ∃ p : t → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i : t, p i y = 1) ∧
      (∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source) ∧
      (∑ i : t, ∫ x in (chartAt E (i : M)).target,
        p i ((chartAt E (i : M)).symm x) * extDeriv (form i) x b ∂μ) = 0 := by
  obtain ⟨t, p, hpNonneg, hpOne, hpSupp, _, hZero⟩ :=
    compactHolomorphicChartedSpace_stokes_smoothPartition (μ := μ) b form hSmooth hTrans hForm
  exact ⟨t, p, hpNonneg, hpOne, hpSupp, hZero⟩

end

end Uniruledness.AbelianCover
