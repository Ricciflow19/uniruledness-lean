import Uniruledness.AbelianCover.CoordinateWedgeSquareDifference
import Uniruledness.AbelianCover.HolomorphicAtlasStokes

/-!
# A curvature pairing depends only on the closed two-form class
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure ContinuousAlternatingMap
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M E ι : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump E] {μ : Measure E} [IsAddHaarMeasure μ]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a compact complex threefold, the pairing of a closed curvature
two-form with the square of a closed two-form is unchanged by adding
the exterior derivative of a globally compatible one-form. -/
theorem finiteHolomorphicAtlas_curvatureIntegral_eq_of_exact_difference
    (b : Module.Basis (Fin 6) ℝ E) (c : ι → OpenPartialHomeomorph M E)
    (A : ι → ι → E → E →L[ℂ] E) (p : ι → M → ℝ)
    (D η ξ : ι → E → Form (E := E) 2) (θ : ι → E → E →L[ℝ] ℝ)
    (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
    (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
    (hTrans : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      ContDiffAt ℂ 2 ((c i).symm.trans (c j)) x)
    (hDeriv : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hSmooth : ∀ σ ∈ ({D, η, ξ} : Set (ι → E → Form (E := E) 2)),
      ∀ i, ContDiffOn ℝ ∞ (σ i) (c i).target)
    (hClosed : ∀ σ ∈ ({D, η, ξ} : Set (ι → E → Form (E := E) 2)),
      ∀ i, ∀ x ∈ (c i).target, extDeriv (σ i) x = 0)
    (hForm : ∀ σ ∈ ({D, η, ξ} : Set (ι → E → Form (E := E) 2)),
      ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
        σ i x = (σ j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ))
    (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) (c i).target)
    (hθForm : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      θ i x = (θ j (((c i).symm.trans (c j)) x)).comp ((A i j x).restrictScalars ℝ))
    (hExact : ∀ i, ∀ x ∈ (c i).target,
      η i x - ξ i x = extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ i y)) x) :
    (∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
      coordinateWedgeTwo (D i x) (coordinateTwoFormPower (η i x) 2) b ∂μ) =
    ∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
      coordinateWedgeTwo (D i x) (coordinateTwoFormPower (ξ i x) 2) b ∂μ := by
  let G (i : ι) (x : E) := coordinateTwoFormPower (η i x + ξ i x) 1
  let B (i : ι) (x : E) := coordinateWedgeTwo (D i x) (G i x)
  let Γ (i : ι) (x : E) := coordinateWedgeOne (θ i x) (B i x)
  have hS (i : ι) : ContDiffOn ℝ ∞ (fun x => η i x + ξ i x) (c i).target :=
    (hSmooth η (by simp) i).add (hSmooth ξ (by simp) i)
  have hC (i : ι) (x : E) (hx : x ∈ (c i).target) :
      extDeriv (fun y => η i y + ξ i y) x = 0 := by
    have hU := (c i).open_target.mem_nhds hx
    change extDeriv (η i + ξ i) x = 0
    rw [extDeriv_add ((hSmooth η (by simp) i).contDiffAt hU |>.differentiableAt (by simp))
      ((hSmooth ξ (by simp) i).contDiffAt hU |>.differentiableAt (by simp)),
      hClosed η (by simp) i x hx, hClosed ξ (by simp) i x hx, add_zero]
  have hG (i : ι) := coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target
    (fun x => η i x + ξ i x) (hS i) (hC i) 1
  have hB (i : ι) := coordinateWedgeTwo_smooth_closed_of_closed (c i).open_target (D i) (G i)
    (hSmooth D (by simp) i) (hClosed D (by simp) i) (hG i).1 (hG i).2
  have hΓ (i : ι) : ContDiffOn ℝ 1 (Γ i) (c i).target :=
    coordinateWedgeOne_contDiffOn (hθ i) ((hB i).1.of_le (by simp))
  have hΓForm (i j : ι) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      Γ i x = (Γ j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) := by
    dsimp only [Γ, B, G]
    rw [hθForm i j x hx, hForm D (by simp) i j x hx, hForm η (by simp) i j x hx,
      hForm ξ (by simp) i j x hx]
    let L : Form (E := E) 2 →ₗ[ℝ] Form (E := E) 2 :=
      ContinuousAlternatingMap.compContinuousLinearMapₗ ((A i j x).restrictScalars ℝ)
    have hAdd : (η j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) +
        (ξ j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) =
        (η j (((c i).symm.trans (c j)) x) + ξ j (((c i).symm.trans (c j)) x)).compContinuousLinearMap
          ((A i j x).restrictScalars ℝ) :=
      (L.map_add (η j (((c i).symm.trans (c j)) x)) (ξ j (((c i).symm.trans (c j)) x))).symm
    rw [hAdd, coordinateTwoFormPower_pullback,
      coordinateWedgeTwo_pullback, coordinateWedgeOne_pullback]
  have hZero := finiteHolomorphicAtlas_integral_extDeriv_eq_zero (μ := μ) b c A p Γ
    hpOne hpSupp hpSmooth hΓ hTrans hDeriv hΓForm
  let F (σ : ι → E → Form (E := E) 2) (i : ι) (x : E) :=
    p i ((c i).symm x) * coordinateWedgeTwo (D i x) (coordinateTwoFormPower (σ i x) 2) b
  have hInt (σ) (hσ : σ ∈ ({D, η, ξ} : Set (ι → E → Form (E := E) 2))) (i : ι) :
      IntegrableOn (F σ i) (c i).target μ := by
    apply integrableOn_weightedChartDensity (c i) (p i) _ (hpSupp i) (hpSmooth i i).continuousOn
    have hPower := (coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target
      (σ i) (hSmooth σ hσ i) (hClosed σ hσ i) 2).1.continuousOn
    exact coordinateWedgeTwo_apply_continuousOn (hSmooth D (by simp) i).continuousOn hPower b
  change (∑ i, ∫ x in (c i).target, F η i x ∂μ) = ∑ i, ∫ x in (c i).target, F ξ i x ∂μ
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hZero]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_sub (hInt η (by simp) i) (hInt ξ (by simp) i)]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  have hU := (c i).open_target.mem_nhds hx
  have hW := extDeriv_coordinateWedgeOne_of_closed (θ i) (B i) x
    ((hθ i).contDiffAt hU |>.differentiableAt (by norm_num))
    ((hB i).1.contDiffAt hU |>.differentiableAt (by simp)) ((hB i).2 x hx)
  have hPoint : coordinateWedgeTwo (D i x) (coordinateTwoFormPower (η i x) 2) -
      coordinateWedgeTwo (D i x) (coordinateTwoFormPower (ξ i x) 2) = extDeriv (Γ i) x := by
    change coordinateWedgeTwoLinearRight (D i x) _ - coordinateWedgeTwoLinearRight (D i x) _ = _
    rw [← map_sub, coordinateTwoFormPower_two_sub b]
    change coordinateWedgeTwo (D i x) (coordinateWedgeTwo (η i x - ξ i x) (G i x)) = _
    rw [coordinateWedgeTwo_swap b (D i x), hExact i x hx]
    exact hW.symm
  dsimp only [F]
  rw [← mul_sub, ← ContinuousAlternatingMap.sub_apply, hPoint]

end

end Uniruledness.AbelianCover
