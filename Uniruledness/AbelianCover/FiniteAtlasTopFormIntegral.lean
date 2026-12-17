import Uniruledness.AbelianCover.ChartOverlapTopFormIntegral

/-!
# Integration of compatible top forms with finite chart partitions
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators

noncomputable section

variable {M E I ι κ : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] [DecidableEq I] [Fintype ι] [Fintype κ]
  {μ : Measure E} [IsAddHaarMeasure μ]

omit [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [BorelSpace E] [Fintype I] [DecidableEq I] [Fintype ι] [IsAddHaarMeasure μ] in
private theorem integral_partition_split {U : Set E} (hU : MeasurableSet U)
    (a : E → ℝ) (p : κ → E → ℝ) (hOne : ∀ x ∈ U, ∑ j, p j x = 1)
    (hInt : ∀ j, IntegrableOn (fun x => p j x * a x) U μ) :
    (∫ x in U, a x ∂μ) = ∑ j, ∫ x in U, p j x * a x ∂μ := by
  classical
  rw [← integral_finsetSum Finset.univ (fun j _ => hInt j)]
  apply setIntegral_congr_fun hU
  intro x hx
  change a x = ∑ j, p j x * a x
  rw [← Finset.sum_mul, hOne x hx, one_mul]

/-- The finite partition-of-unity integrals for two holomorphic
atlases agree when the top form is compatible on their overlaps. -/
theorem finiteAtlasTopFormIntegral_eq
    (b : Module.Basis I ℝ E) (c : ι → OpenPartialHomeomorph M E)
    (d : κ → OpenPartialHomeomorph M E) (A : ι → κ → E → E →L[ℂ] E)
    (p : ι → M → ℝ) (q : κ → M → ℝ)
    (η : ι → E → E [⋀^I]→L[ℝ] ℝ) (θ : κ → E → E [⋀^I]→L[ℝ] ℝ)
    (hpOne : ∀ x, ∑ i, p i x = 1) (hqOne : ∀ x, ∑ j, q j x = 1)
    (hpSupp : ∀ i, Function.support (p i) ⊆ (c i).source)
    (hqSupp : ∀ j, Function.support (q j) ⊆ (d j).source)
    (hDeriv : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source,
      HasFDerivAt ((c i).symm.trans (d j)) (A i j x) x)
    (hForm : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source,
      η i x = (θ j (((c i).symm.trans (d j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ))
    (hIntC : ∀ i j, IntegrableOn (fun x => (p i ((c i).symm x) * q j ((c i).symm x)) * η i x b)
      (c i).target μ)
    (hIntD : ∀ i j, IntegrableOn (fun x => (p i ((d j).symm x) * q j ((d j).symm x)) * θ j x b)
      (d j).target μ) :
    (∑ i, ∫ x in (c i).target, p i ((c i).symm x) * η i x b ∂μ) =
      ∑ j, ∫ y in (d j).target, q j ((d j).symm y) * θ j y b ∂μ := by
  classical
  have hC (i : ι) :
      (∫ x in (c i).target, p i ((c i).symm x) * η i x b ∂μ) =
        ∑ j, ∫ x in (c i).target, (p i ((c i).symm x) * q j ((c i).symm x)) * η i x b ∂μ := by
    have heq (j : κ) :
        (fun x => q j ((c i).symm x) * (p i ((c i).symm x) * η i x b)) =
          (fun x => (p i ((c i).symm x) * q j ((c i).symm x)) * η i x b) := by
      funext x
      ac_rfl
    have h := integral_partition_split (μ := μ) (c i).open_target.measurableSet
      (fun x => p i ((c i).symm x) * η i x b) (fun j x => q j ((c i).symm x))
      (fun x _ => hqOne ((c i).symm x)) (fun j => by rw [heq j]; exact hIntC i j)
    simpa only [heq] using h
  have hD (j : κ) :
      (∫ x in (d j).target, q j ((d j).symm x) * θ j x b ∂μ) =
        ∑ i, ∫ x in (d j).target, (p i ((d j).symm x) * q j ((d j).symm x)) * θ j x b ∂μ := by
    simpa only [← mul_assoc] using
      (integral_partition_split (d j).open_target.measurableSet
        (fun x => q j ((d j).symm x) * θ j x b) (fun i x => p i ((d j).symm x))
        (fun x _ => hpOne ((d j).symm x)) (fun i => by simpa only [← mul_assoc] using hIntD i j))
  have hPair (i : ι) (j : κ) :
      (∫ x in (c i).target, (p i ((c i).symm x) * q j ((c i).symm x)) * η i x b ∂μ) =
      ∫ y in (d j).target, (p i ((d j).symm y) * q j ((d j).symm y)) * θ j y b ∂μ := by
    apply integral_weightedTopForm_eq_on_overlap b (c i) (d j) (A i j) (fun x => p i x * q j x)
      (η i) (θ j) _ (hDeriv i j) (hForm i j)
    intro x hx
    exact ⟨hpSupp i (left_ne_zero_of_mul hx), hqSupp j (right_ne_zero_of_mul hx)⟩
  simp_rw [hC, hD, hPair]
  exact Finset.sum_comm

end

end Uniruledness.AbelianCover
