import Uniruledness.AbelianCover.KahlerScalarChartCompatibility

/-!
# The Kähler scalar integral is independent of the chart partition
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set ContinuousAlternatingMap
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M E ι : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype ι]

omit [NormedSpace ℝ E] in
private theorem continuous_chartWeight_of_partition
    (c : ι → OpenPartialHomeomorph M E) (p : ι → M → ℝ)
    (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
    (hpCont : ∀ i j, ContinuousOn (fun x => p j ((c i).symm x)) (c i).target) (j : ι) :
    Continuous (p j) := by
  have hCover (x : M) : ∃ i, x ∈ (c i).source := by
    by_contra! hMissing
    have hZero (i : ι) : p i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hMissing i (hpSupp i h))
    exact zero_ne_one (by simpa only [hZero, Finset.sum_const_zero] using hpOne x)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨i, hi⟩ := hCover x
  have hLocal := (hpCont i j).comp (c i).continuousOn (c i).mapsTo
  have hNear : (fun y => p j ((c i).symm (c i y))) =ᶠ[𝓝 x] p j :=
    ((c i).open_source.eventually_mem hi).mono (fun y hy => congrArg (p j) ((c i).left_inv hy))
  exact (hLocal.continuousAt ((c i).open_source.mem_nhds hi)).congr_of_eventuallyEq hNear.symm

variable [CompactSpace M] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump E] [ChartedSpace E M] {μ : Measure E} [IsAddHaarMeasure μ]

/-- The normalized scalar integral of a global continuous scalar against
the Kähler top wedge agrees for two finite smooth chart partitions. -/
theorem compactHolomorphicChartedSpace_scalarIntegrals_eq_for_partitions
    (n : ℕ) (b : Module.Basis (Fin (2 * n)) ℝ E)
    (η : M → E → E [⋀^Fin 2]→L[ℝ] ℝ) (s : C(M, ℝ))
    (t u : Finset M) (p : t → M → ℝ) (q : u → M → ℝ)
    (hpOne : ∀ x, ∑ i : t, p i x = 1) (hqOne : ∀ x, ∑ j : u, q j x = 1)
    (hpSupp : ∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source)
    (hqSupp : ∀ j : u, tsupport (q j) ⊆ (chartAt E (j : M)).source)
    (hpSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt E (i : M)).symm x))
        (chartAt E (i : M)).target)
    (hqSmooth : ∀ i j : u, ContDiffOn ℝ 1 (fun x => q j ((chartAt E (i : M)).symm x))
        (chartAt E (i : M)).target)
    (hSmooth : ∀ i : M, ContDiffOn ℝ ∞ (η i) (chartAt E i).target)
    (hClosed : ∀ i : M, ∀ x ∈ (chartAt E i).target, extDeriv (η i) x = 0)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      DifferentiableAt ℂ ((chartAt E i).symm.trans (chartAt E j)) x)
    (hForm : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      η i x = (η j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ)) :
    (∑ i : t, ∫ x in (chartAt E (i : M)).target, p i ((chartAt E (i : M)).symm x) *
      ((s ((chartAt E (i : M)).symm x) / 2) * coordinateTwoFormPower (η i x) n b / (n.factorial : ℝ)) ∂μ) =
    ∑ j : u, ∫ x in (chartAt E (j : M)).target, q j ((chartAt E (j : M)).symm x) *
      ((s ((chartAt E (j : M)).symm x) / 2) * coordinateTwoFormPower (η j x) n b / (n.factorial : ℝ)) ∂μ := by
  let c (i : t) := chartAt E (i : M)
  let d (j : u) := chartAt E (j : M)
  let A (i : t) (j : u) (x : E) := fderiv ℂ ((c i).symm.trans (d j)) x
  let Ω (i : M) (x : E) :=
    ((s ((chartAt E i).symm x) / 2) / (n.factorial : ℝ)) • coordinateTwoFormPower (η i x) n
  have hCont (i : M) : ContinuousOn (Ω i) (chartAt E i).target := by
    have hs := s.continuous.comp_continuousOn (chartAt E i).symm.continuousOn
    have hPower := (coordinateTwoFormPower_smooth_closed_of_closed (chartAt E i).open_target
      (η i) (hSmooth i) (hClosed i) n).1.continuousOn
    exact ((hs.div_const 2).div_const _).smul hPower
  have hPull (i : t) (j : u) (x : E) (hx : x ∈ ((c i).symm.trans (d j)).source) :
      Ω i x = (Ω j (((c i).symm.trans (d j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) := by
    let T := (c i).symm.trans (d j)
    let L : (E [⋀^Fin (2 * n)]→L[ℝ] ℝ) →ₗ[ℝ] E [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.compContinuousLinearMapₗ ((A i j x).restrictScalars ℝ)
    have hPoint : (d j).symm (T x) = (c i).symm x := (d j).left_inv hx.2
    change Ω i x = L (Ω j (T x))
    dsimp only [Ω]
    rw [map_smul, hPoint, hForm i j x hx, coordinateTwoFormPower_pullback]
    rfl
  have hI := finiteAtlasContinuousTopFormIntegral_eq (μ := μ) b c d A p q (fun i => Ω i) (fun j => Ω j)
    hpOne hqOne hpSupp hqSupp
    (continuous_chartWeight_of_partition c p hpOne hpSupp (fun i j => (hpSmooth i j).continuousOn))
    (continuous_chartWeight_of_partition d q hqOne hqSupp (fun i j => (hqSmooth i j).continuousOn))
    (fun i => (ContinuousAlternatingMap.apply ℝ E ℝ b).continuous.comp_continuousOn (hCont i))
    (fun j => (ContinuousAlternatingMap.apply ℝ E ℝ b).continuous.comp_continuousOn (hCont j))
    (fun i j x hx => (hTrans i j x hx).hasFDerivAt) hPull
  simpa only [Ω, ContinuousAlternatingMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, c, d] using hI

/-- The pairing of a compatible continuous two-form with a power of a
closed form is independent of the smooth chart partition used to integrate it. -/
theorem compactHolomorphicChartedSpace_curvaturePairings_eq_for_partitions
    (k : ℕ) (b : Module.Basis (Fin (2 * k + 2)) ℝ E)
    (D η : M → E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (t u : Finset M) (p : t → M → ℝ) (q : u → M → ℝ)
    (hpOne : ∀ x, ∑ i : t, p i x = 1) (hqOne : ∀ x, ∑ j : u, q j x = 1)
    (hpSupp : ∀ i : t, tsupport (p i) ⊆ (chartAt E (i : M)).source)
    (hqSupp : ∀ j : u, tsupport (q j) ⊆ (chartAt E (j : M)).source)
    (hpSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((chartAt E (i : M)).symm x))
        (chartAt E (i : M)).target)
    (hqSmooth : ∀ i j : u, ContDiffOn ℝ 1 (fun x => q j ((chartAt E (i : M)).symm x))
        (chartAt E (i : M)).target)
    (hD : ∀ i : M, ContinuousOn (D i) (chartAt E i).target)
    (hSmooth : ∀ i : M, ContDiffOn ℝ ∞ (η i) (chartAt E i).target)
    (hClosed : ∀ i : M, ∀ x ∈ (chartAt E i).target, extDeriv (η i) x = 0)
    (hTrans : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      DifferentiableAt ℂ ((chartAt E i).symm.trans (chartAt E j)) x)
    (hDForm : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      D i x = (D j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ))
    (hForm : ∀ i j : M, ∀ x ∈ ((chartAt E i).symm.trans (chartAt E j)).source,
      η i x = (η j (((chartAt E i).symm.trans (chartAt E j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt E i).symm.trans (chartAt E j)) x).restrictScalars ℝ)) :
    (∑ i : t, ∫ x in (chartAt E (i : M)).target, p i ((chartAt E (i : M)).symm x) *
      coordinateWedgeTwo (D i x) (coordinateTwoFormPower (η i x) k) b ∂μ) =
    ∑ j : u, ∫ x in (chartAt E (j : M)).target, q j ((chartAt E (j : M)).symm x) *
      coordinateWedgeTwo (D j x) (coordinateTwoFormPower (η j x) k) b ∂μ := by
  let c (i : t) := chartAt E (i : M)
  let d (j : u) := chartAt E (j : M)
  let A (i : t) (j : u) (x : E) := fderiv ℂ ((c i).symm.trans (d j)) x
  let Ω (i : M) (x : E) := coordinateWedgeTwo (D i x) (coordinateTwoFormPower (η i x) k)
  have hCont (i : M) : ContinuousOn (fun x => Ω i x b) (chartAt E i).target := by
    have hPower := (coordinateTwoFormPower_smooth_closed_of_closed (chartAt E i).open_target
      (η i) (hSmooth i) (hClosed i) k).1.continuousOn
    exact coordinateWedgeTwo_apply_continuousOn (hD i) hPower b
  have hPull (i : t) (j : u) (x : E) (hx : x ∈ ((c i).symm.trans (d j)).source) :
      Ω i x = (Ω j (((c i).symm.trans (d j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) := by
    dsimp only [Ω]
    rw [hDForm i j x hx, hForm i j x hx, coordinateTwoFormPower_pullback, coordinateWedgeTwo_pullback]
  exact finiteAtlasContinuousTopFormIntegral_eq (μ := μ) b c d A p q (fun i => Ω i) (fun j => Ω j)
    hpOne hqOne hpSupp hqSupp
    (continuous_chartWeight_of_partition c p hpOne hpSupp (fun i j => (hpSmooth i j).continuousOn))
    (continuous_chartWeight_of_partition d q hqOne hqSupp (fun i j => (hqSmooth i j).continuousOn))
    (fun i => hCont i) (fun j => hCont j)
    (fun i j x hx => (hTrans i j x hx).hasFDerivAt) hPull

end

end Uniruledness.AbelianCover
