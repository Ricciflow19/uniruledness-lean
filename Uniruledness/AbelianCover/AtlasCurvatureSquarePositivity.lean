import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing

/-!
# Strict positivity of the square pairing from a local density
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E] [Fintype I]
  {μ : Measure E} [IsAddHaarMeasure μ]

/-- A nonnegative square-wedge density has strictly positive integral
if the density and a subordinate weight are positive at the same point. -/
theorem atlasCurvatureSquareIntegral_pos_of_density
    (b : Module.Basis (Fin 6) ℝ E) (c : I → OpenPartialHomeomorph M E)
    (A : I → I → E → E →L[ℂ] E) (p : I → M → ℝ)
    (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
    (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
    (hpNonneg : ∀ i x, 0 ≤ p i x)
    (D α : closedChartTwoForms c A)
    (hNonneg : ∀ i x, x ∈ (c i).target →
      0 ≤ coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (α.val i x) 2) b)
    (i : I) (x : E) (hx : x ∈ (c i).target) (hWeight : 0 < p i ((c i).symm x))
    (hStrict : 0 < coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (α.val i x) 2) b) :
    0 < atlasCurvatureSquareIntegral (μ := μ) b c A p D α := by
  classical
  let g (j : I) (y : E) := coordinateWedgeTwo (D.val j y) (coordinateTwoFormPower (α.val j y) 2) b
  let f (j : I) (y : E) := p j ((c j).symm y) * g j y
  have hNonnegF (j : I) (y : E) (hy : y ∈ (c j).target) : 0 ≤ f j y :=
    mul_nonneg (hpNonneg j _) (hNonneg j y hy)
  have hContG : ContinuousOn (g i) (c i).target := by
    have hPower := coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (α.val i)
      (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible α) i)
      (closedChartTwoForms_closed α i) 2
    exact coordinateWedgeTwo_apply_continuousOn
      (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D) i).continuousOn
      hPower.1.continuousOn b
  have hCont : ContinuousOn (f i) (c i).target := (hpSmooth i i).continuousOn.mul hContG
  have hIntegrable : IntegrableOn (f i) (c i).target μ :=
    integrableOn_weightedChartDensity (c i) (p i) (g i) (hpSupp i) (hpSmooth i i).continuousOn hContG
  have hAE : 0 ≤ᵐ[μ.restrict (c i).target] f i := by
    filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with y hy
    exact hNonnegF i y hy
  have hAt : 0 < ∫ y in (c i).target, f i y ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hAE hIntegrable).mpr
    have hFx : 0 < f i x := mul_pos hWeight hStrict
    obtain ⟨U, hU, hxU, hSub⟩ := _root_.continuousOn_iff.mp hCont x hx (Ioi 0) isOpen_Ioi hFx
    have hNZ : (U ∩ (c i).target).Nonempty := ⟨x, hxU, hx⟩
    have hInc : U ∩ (c i).target ⊆ Function.support (f i) ∩ (c i).target :=
      fun y hy => ⟨(hSub hy).ne', hy.2⟩
    exact ((hU.inter (c i).open_target).measure_pos (μ := μ) hNZ).trans_le (measure_mono hInc)
  change 0 < ∑ j, ∫ y in (c j).target, f j y ∂μ
  exact hAt.trans_le (Finset.single_le_sum
    (fun j _ => setIntegral_nonneg (c j).open_target.measurableSet (hNonnegF j)) (Finset.mem_univ i))

end

end Uniruledness.AbelianCover
