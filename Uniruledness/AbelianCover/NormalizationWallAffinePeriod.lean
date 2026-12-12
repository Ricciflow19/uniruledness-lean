import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing
import Uniruledness.AbelianCover.NormalizationWallAffineStokes
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# The de Rham period of holomorphic affine wall parameters
-/

namespace Uniruledness.AbelianCover

open MeasureTheory Metric
open scoped BigOperators ContDiff

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationWallAffinePeriod_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A (i j : Z) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x

section AffineParameters

variable (L : Fin 2 → C(ℂ, Z))
  (hAnalytic : ∀ e a z, L e z ∈ (c a).source → AnalyticAt ℂ (c a ∘ L e) z)
  (hInv : ∀ z : ℂ, z ≠ 0 → L 0 z = L 1 z⁻¹)

private def wallPeriodRepresentative (η : closedChartTwoForms c A) : ℝ :=
  ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationWallAreaDensity L η.val e z

include hAnalytic hInv in
set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The summed area pairing on a wall with two holomorphic affine parameters depends only
on the real degree-two cohomology class. -/
def normalizationWallDeRhamPeriod : AtlasDeRhamTwo c A → ℝ := by
  intro a
  refine Quotient.liftOn a (wallPeriodRepresentative L) ?_
  intro η ξ h
  have hExact : η - ξ ∈ exactChartTwoForms c A :=
    (Submodule.quotientRel_def (R := ℝ) (exactChartTwoForms c A) (x := η) (y := ξ)).mp h
  obtain ⟨θ, hθ, hθForm, hD⟩ := exactChartTwoForms_exists_covectorPrimitive hExact
  refine normalizationWallAreaIntegral_eq_of_exact_difference L hAnalytic hInv
    θ hθ hθForm η.val ξ.val ?_ ?_ hD
  · intro σ hσ i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    · exact (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i).continuousOn
    · exact (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible ξ) i).continuousOn
  · intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl
    · exact smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η)
    · exact smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible ξ)

include hAnalytic hInv in
set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every Kähler class pairs positively with a wall with two holomorphic affine parameters. -/
theorem normalizationWallDeRhamPeriod_pos_of_kahler
    (hImmersion : ∀ e a z, L e z ∈ (c a).source → fderiv ℂ (c a ∘ L e) z 1 ≠ 0) {a : AtlasDeRhamTwo c A}
    (ha : a ∈ kahlerChartClasses c A) : 0 < normalizationWallDeRhamPeriod L hAnalytic hInv a := by
  obtain ⟨η, _, hPos, hEq⟩ := ha
  rw [← hEq]
  change 0 < ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationWallAreaDensity L η.val e z
  have hArea (e : Fin 2) := normalizationWall_unitDisk_kahlerArea_pos L hAnalytic hImmersion η.val
    (fun i => (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i).continuousOn)
    hPos (smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η)) e
  rw [Fin.sum_univ_two]
  exact add_pos (hArea 0) (hArea 1)

include hAnalytic hInv in
set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The period of the sum of two classes is the sum of their periods. -/
theorem normalizationWallDeRhamPeriod_add (a b : AtlasDeRhamTwo c A) :
    normalizationWallDeRhamPeriod L hAnalytic hInv (a + b) =
      normalizationWallDeRhamPeriod L hAnalytic hInv a + normalizationWallDeRhamPeriod L hAnalytic hInv b := by
  refine Quotient.inductionOn a fun η => Quotient.inductionOn b fun ξ => ?_
  change wallPeriodRepresentative L (η + ξ) = wallPeriodRepresentative L η + wallPeriodRepresentative L ξ
  have hInt (α : closedChartTwoForms c A) (e : Fin 2) :
      IntegrableOn (normalizationWallAreaDensity L α.val e) (ball (0 : ℂ) 1) := by
    have hC := normalizationWallAreaDensity_continuous L hAnalytic α.val
      (fun i => (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible α) i).continuousOn)
      (smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible α)) e
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  unfold wallPeriodRepresentative
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have h : normalizationWallAreaDensity L (η + ξ : closedChartTwoForms c A).val e =
      fun z => normalizationWallAreaDensity L η.val e z +
        normalizationWallAreaDensity L ξ.val e z := by
    funext z
    rfl
  rw [h, integral_add (hInt η e) (hInt ξ e)]

include hAnalytic hInv in
set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The wall period scales by the scalar multiplying the class. -/
theorem normalizationWallDeRhamPeriod_smul (r : ℝ) (a : AtlasDeRhamTwo c A) :
    normalizationWallDeRhamPeriod L hAnalytic hInv (r • a) = r * normalizationWallDeRhamPeriod L hAnalytic hInv a := by
  refine Quotient.inductionOn a fun η => ?_
  change wallPeriodRepresentative L (r • η) = r * wallPeriodRepresentative L η
  unfold wallPeriodRepresentative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have h : normalizationWallAreaDensity L (r • η : closedChartTwoForms c A).val e =
      fun z => r * normalizationWallAreaDensity L η.val e z := by
    funext z
    rfl
  rw [h, integral_const_mul]

/-- Integration on a wall with two holomorphic affine parameters is a real linear
functional on degree-two de Rham classes. -/
def normalizationWallDeRhamPeriodLinear : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ where
  toFun := normalizationWallDeRhamPeriod L hAnalytic hInv
  map_add' := normalizationWallDeRhamPeriod_add L hAnalytic hInv
  map_smul' := normalizationWallDeRhamPeriod_smul L hAnalytic hInv

end AffineParameters

end

end Uniruledness.AbelianCover
