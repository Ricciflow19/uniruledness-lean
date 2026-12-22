import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Uniruledness.AbelianCover.CoordinateTopFormChangeOfVariables

/-!
# Integration of a top form supported in a chart overlap
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure Set

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] [DecidableEq I]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- A weight supported in a holomorphic chart overlap gives the same
integral of a compatible top form in either chart. -/
theorem integral_weightedTopForm_eq_on_overlap
    (b : Module.Basis I ℝ E) (c d : OpenPartialHomeomorph M E)
    (A : E → E →L[ℂ] E) (w : M → ℝ)
    (η θ : E → E [⋀^I]→L[ℝ] ℝ)
    (hSupport : Function.support w ⊆ c.source ∩ d.source)
    (hDeriv : ∀ x ∈ (c.symm.trans d).source, HasFDerivAt (c.symm.trans d) (A x) x)
    (hForm : ∀ x ∈ (c.symm.trans d).source,
      η x = (θ ((c.symm.trans d) x)).compContinuousLinearMap ((A x).restrictScalars ℝ)) :
    (∫ x in c.target, w (c.symm x) * η x b ∂μ) =
      ∫ y in d.target, w (d.symm y) * θ y b ∂μ := by
  let f := c.symm.trans d
  have hC : (∫ x in c.target, w (c.symm x) * η x b ∂μ) =
      ∫ x in f.source, w (c.symm x) * η x b ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.open_target.measurableSet
    · rw [show f.source = c.target ∩ c.symm ⁻¹' d.source from c.symm.trans_source d]
      exact inter_subset_left
    · intro x hx
      have hx' : c.symm x ∉ d.source := fun h => hx.2 ⟨hx.1, h⟩
      have hw : w (c.symm x) = 0 := by
        by_contra hn
        exact hx' (hSupport hn).2
      simp only [hw, zero_mul]
  have hD : (∫ x in d.target, w (d.symm x) * θ x b ∂μ) =
      ∫ x in f.target, w (d.symm x) * θ x b ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero d.open_target.measurableSet
    · rw [show f.target = d.target ∩ d.symm ⁻¹' c.source from c.symm.trans_target d]
      exact inter_subset_left
    · intro x hx
      have hx' : d.symm x ∉ c.source := fun h => hx.2 ⟨hx.1, h⟩
      have hw : w (d.symm x) = 0 := by
        by_contra hn
        exact hx' (hSupport hn).1
      simp only [hw, zero_mul]
  rw [hC, hD]
  change (∫ x in f.source, (w (c.symm x) • η x) b ∂μ) =
    ∫ x in f.target, (w (d.symm x) • θ x) b ∂μ
  apply integral_topForm_pullback_holomorphic b f A _ _ hDeriv
  intro x hx
  have hIn : c.symm x ∈ d.source := hx.2
  have hPoint : d.symm (f x) = c.symm x := d.left_inv hIn
  rw [hForm x hx, hPoint]
  rfl

end

end Uniruledness.AbelianCover
