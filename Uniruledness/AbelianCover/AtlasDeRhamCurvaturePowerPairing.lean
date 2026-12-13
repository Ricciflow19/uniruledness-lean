import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing
import Uniruledness.AbelianCover.CoordinateWedgePowerDifference

/-!
# Curvature pairings with two-form powers in arbitrary dimension
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure ContinuousAlternatingMap Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump E] {μ : Measure E} [IsAddHaarMeasure μ]

variable (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) (p : I → M → ℝ)

omit [CompactSpace M] [HasContDiffBump E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [BorelSpace E] [IsAddHaarMeasure μ] in
/-- The integral of a curvature two-form against the indicated power of
another two-form on the chosen finite atlas. -/
def atlasCurvaturePowerIntegral (m : ℕ) (b : Module.Basis (Fin (2 * m + 2)) ℝ E)
    (C η : closedChartTwoForms c A) : ℝ :=
  ∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
    coordinateWedgeTwo (C.val i x) (coordinateTwoFormPower (η.val i x) m) b ∂μ

variable (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
  (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
  (hTrans : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, ContDiffAt ℂ 2 ((c i).symm.trans (c j)) x)
  (hDeriv : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
include hpOne hpSupp hpSmooth hTrans hDeriv in
/-- The curvature integral is unchanged by an exact change of the
curvature representative. -/
theorem atlasCurvaturePowerIntegral_eq_of_exact_left (m : ℕ)
    (b : Module.Basis (Fin (2 * m + 2)) ℝ E) (C D η : closedChartTwoForms c A)
    (h : C - D ∈ exactChartTwoForms c A) :
    atlasCurvaturePowerIntegral (μ := μ) c A p m b C η = atlasCurvaturePowerIntegral (μ := μ) c A p m b D η := by
  let G (i : I) (x : E) := coordinateTwoFormPower (η.val i x) m
  have hG (i : I) := coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (η.val i)
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i) (closedChartTwoForms_closed η i) m
  let B : smoothCompatibleChartForms c A (2 * m) := ⟨G, fun i => (hG i).1, by
    intro i j x hx
    unfold G
    rw [smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η) i j x hx,
      coordinateTwoFormPower_pullback]⟩
  exact atlasClosedTwoForm_wedgeIntegral_eq_of_exact (μ := μ) c A p hpOne hpSupp hpSmooth hTrans hDeriv
    b C D h B (fun i => (hG i).2)

set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
include hpOne hpSupp hpSmooth hTrans hDeriv in
/-- The curvature integral is unchanged by an exact change in the
two-form raised to a positive wedge power. -/
theorem atlasCurvaturePowerIntegral_eq_of_exact_right (m : ℕ)
    (b : Module.Basis (Fin (2 * (m + 1) + 2)) ℝ E) (C η ξ : closedChartTwoForms c A)
    (h : η - ξ ∈ exactChartTwoForms c A) :
    atlasCurvaturePowerIntegral (μ := μ) c A p (m + 1) b C η =
      atlasCurvaturePowerIntegral (μ := μ) c A p (m + 1) b C ξ := by
  let G (i : I) (x : E) := coordinateWedgePowerDifferenceFactor (η.val i x) (ξ.val i x) m
  let B (i : I) (x : E) := coordinateWedgeTwo (C.val i x) (G i x)
  have hSmooth (ζ : closedChartTwoForms c A) (i : I) := smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible ζ) i
  have hG (i : I) := coordinateWedgePowerDifferenceFactor_smooth_closed (c i).open_target
    (η.val i) (ξ.val i) (hSmooth η i) (hSmooth ξ i)
    (closedChartTwoForms_closed η i) (closedChartTwoForms_closed ξ i) m
  have hB (i : I) := coordinateWedgeTwo_smooth_closed_of_closed (c i).open_target (C.val i) (G i)
    (hSmooth C i) (closedChartTwoForms_closed C i) (hG i).1 (hG i).2
  have hCompat (ζ : closedChartTwoForms c A) := smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible ζ)
  let Bc : smoothCompatibleChartForms c A (2 * m + 2) := ⟨B, fun i => (hB i).1, by
    intro i j x hx
    unfold B G
    rw [hCompat C i j x hx, hCompat η i j x hx, hCompat ξ i j x hx,
      coordinateWedgePowerDifferenceFactor_pullback, coordinateWedgeTwo_pullback]⟩
  have hTest := atlasClosedTwoForm_wedgeIntegral_eq_of_exact (μ := μ) c A p hpOne hpSupp hpSmooth hTrans hDeriv
    b η ξ h Bc (fun i => (hB i).2)
  let f (ζ : closedChartTwoForms c A) (i : I) (x : E) := p i ((c i).symm x) *
    coordinateWedgeTwo (C.val i x) (coordinateTwoFormPower (ζ.val i x) (m + 1)) b
  let g (ζ : closedChartTwoForms c A) (i : I) (x : E) := p i ((c i).symm x) *
    coordinateWedgeTwo (ζ.val i x) (B i x) b
  have hf (ζ : closedChartTwoForms c A) (i : I) : IntegrableOn (f ζ i) (c i).target μ :=
    integrableOn_weightedChartDensity (c i) (p i) _ (hpSupp i) (hpSmooth i i).continuousOn
      (coordinateWedgeTwo_apply_continuousOn (hSmooth C i).continuousOn
        (coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (ζ.val i) (hSmooth ζ i)
          (closedChartTwoForms_closed ζ i) (m + 1)).1.continuousOn b)
  have hg (ζ : closedChartTwoForms c A) (i : I) : IntegrableOn (g ζ i) (c i).target μ :=
    integrableOn_weightedChartDensity (c i) (p i) _ (hpSupp i) (hpSmooth i i).continuousOn
      (coordinateWedgeTwo_apply_continuousOn (hSmooth ζ i).continuousOn (hB i).1.continuousOn b)
  change (∑ i, ∫ x in (c i).target, f η i x ∂μ) = ∑ i, ∫ x in (c i).target, f ξ i x ∂μ
  change (∑ i, ∫ x in (c i).target, g η i x ∂μ) = ∑ i, ∫ x in (c i).target, g ξ i x ∂μ at hTest
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hDiff := sub_eq_zero.mpr hTest
  rw [← Finset.sum_sub_distrib] at hDiff
  rw [← hDiff]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_sub (hf η i) (hf ξ i), ← integral_sub (hg η i) (hg ξ i)]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x _
  have he : coordinateWedgeTwo (C.val i x) (coordinateTwoFormPower (η.val i x) (m + 1)) -
      coordinateWedgeTwo (C.val i x) (coordinateTwoFormPower (ξ.val i x) (m + 1)) =
      coordinateWedgeTwo (η.val i x) (B i x) - coordinateWedgeTwo (ξ.val i x) (B i x) := by
    change coordinateWedgeTwoLinearRight (C.val i x) _ - coordinateWedgeTwoLinearRight (C.val i x) _ =
      coordinateWedgeTwoLinearLeft (B i x) (η.val i x) - coordinateWedgeTwoLinearLeft (B i x) (ξ.val i x)
    rw [← map_sub, ← map_sub, coordinateTwoFormPower_succ_sub b]
    exact coordinateWedgeTwo_swap b (C.val i x) (η.val i x - ξ.val i x) (G i x)
  dsimp only [f, g]
  rw [← mul_sub, ← mul_sub, ← ContinuousAlternatingMap.sub_apply, ← ContinuousAlternatingMap.sub_apply, he]
  rfl

end

end Uniruledness.AbelianCover
