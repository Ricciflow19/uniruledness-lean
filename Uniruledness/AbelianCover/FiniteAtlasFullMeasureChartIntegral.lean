import Uniruledness.AbelianCover.FiniteAtlasTopFormIntegral

/-!
# Integration in a single full-measure holomorphic chart
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators

noncomputable section

variable {M E I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] [DecidableEq I] [Fintype J] {μ : Measure E} [IsAddHaarMeasure μ]

/-- A compatible top form integrated with a finite atlas partition can be
integrated in a single chart if its complement is negligible in each chart. -/
theorem finiteAtlasTopFormIntegral_eq_of_fullMeasureChart
    (b : Module.Basis I ℝ E) (c : J → OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph M E)
    (A : J → E → E →L[ℂ] E) (w : J → M → ℝ)
    (η : J → E → E [⋀^I]→L[ℝ] ℝ) (θ : E → E [⋀^I]→L[ℝ] ℝ)
    (hOne : ∀ q, ∑ i, w i q = 1) (hSupp : ∀ i, Function.support (w i) ⊆ (c i).source)
    (hAE : ∀ i, ∀ᵐ x ∂μ, (c i).symm x ∈ d.source)
    (hD : ∀ i x, x ∈ ((c i).symm.trans d).source → HasFDerivAt ((c i).symm.trans d) (A i x) x)
    (hForm : ∀ i x, x ∈ ((c i).symm.trans d).source →
      η i x = (θ (((c i).symm.trans d) x)).compContinuousLinearMap ((A i x).restrictScalars ℝ))
    (hInt : ∀ i, IntegrableOn (fun y => w i (d.symm y) * θ y b) d.target μ) :
    (∑ i, ∫ x in (c i).target, w i ((c i).symm x) * η i x b ∂μ) = ∫ y in d.target, θ y b ∂μ := by
  classical
  let w' (i : J) := d.source.indicator (w i)
  have hTerm (i : J) : (∫ x in (c i).target, w i ((c i).symm x) * η i x b ∂μ) =
      ∫ y in d.target, w i (d.symm y) * θ y b ∂μ := by
    calc
      _ = ∫ x in (c i).target, w' i ((c i).symm x) * η i x b ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (hAE i)] with x hx
        change _ = d.source.indicator (w i) ((c i).symm x) * _
        rw [indicator_of_mem hx]
      _ = ∫ y in d.target, w' i (d.symm y) * θ y b ∂μ := by
        apply integral_weightedTopForm_eq_on_overlap b (c i) d (A i) (w' i) (η i) θ _ (hD i) (hForm i)
        intro q hq
        change d.source.indicator (w i) q ≠ 0 at hq
        by_cases hd : q ∈ d.source
        · rw [indicator_of_mem hd] at hq
          exact ⟨hSupp i hq, hd⟩
        · exact (hq (indicator_of_notMem hd _)).elim
      _ = _ := by
        apply setIntegral_congr_fun d.open_target.measurableSet
        intro y hy
        change d.source.indicator (w i) (d.symm y) * _ = _
        rw [indicator_of_mem (d.map_target hy)]
  simp_rw [hTerm]
  rw [← integral_finsetSum Finset.univ (fun i _ => hInt i)]
  apply setIntegral_congr_fun d.open_target.measurableSet
  intro y _
  change (∑ i, w i (d.symm y) * θ y b) = θ y b
  rw [← Finset.sum_mul, hOne (d.symm y), one_mul]

end

end Uniruledness.AbelianCover
