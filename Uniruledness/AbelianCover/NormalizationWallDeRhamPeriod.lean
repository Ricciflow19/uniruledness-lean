import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing
import Uniruledness.AbelianCover.NormalizationCanonicalCubeDeRhamClass
import Uniruledness.AbelianCover.NormalizationWallCanonicalCubeCurvature
import Uniruledness.AbelianCover.NormalizationWallExactTwoFormArea
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# The period of a real cohomology class on the lifted wall
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry MeasureTheory Metric Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationWallPeriod_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A (i j : Z) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x

private def wallPeriodRepresentative (η : closedChartTwoForms c A) : ℝ :=
  ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity η.val e z

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The summed area pairing on the lifted exceptional wall depends only
on the real degree-two cohomology class. -/
def normalizationExceptionalWallDeRhamPeriod : AtlasDeRhamTwo c A → ℝ := by
  intro a
  refine Quotient.liftOn a wallPeriodRepresentative ?_
  intro η ξ h
  have hExact : η - ξ ∈ exactChartTwoForms c A :=
    (Submodule.quotientRel_def (R := ℝ) (exactChartTwoForms c A) (x := η) (y := ξ)).mp h
  obtain ⟨θ, hθ, hθForm, hD⟩ := exactChartTwoForms_exists_covectorPrimitive hExact
  refine normalizationExceptionalWallAreaIntegral_eq_of_exact_difference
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

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every Kähler class pairs positively with the lifted exceptional wall. -/
theorem normalizationExceptionalWallDeRhamPeriod_pos_of_kahler {a : AtlasDeRhamTwo c A}
    (ha : a ∈ kahlerChartClasses c A) : 0 < normalizationExceptionalWallDeRhamPeriod a := by
  obtain ⟨η, _, hPos, hEq⟩ := ha
  rw [← hEq]
  change 0 < ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity η.val e z
  have hArea (e : Fin 2) := normalizationExceptionalWall_unitDisk_kahlerArea_pos η.val
    (fun i => (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i).continuousOn)
    hPos (smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η)) e
  rw [Fin.sum_univ_two]
  exact add_pos (hArea 0) (hArea 1)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 26000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic canonical cube class has normalized period minus three
on the exceptional wall, as computed by the algebraic line degree. -/
theorem normalizationCanonicalCubeCurvatureClass_wallPeriod_eq_neg_three :
    -(1 / (4 * Real.pi)) * normalizationExceptionalWallDeRhamPeriod normalizationCanonicalCubeCurvatureClass = -3 := by
  let m := normalizationCanonicalCubeReferenceMetric
  let η := normalizationCanonicalCubeCurvatureRepresentative m
  let q := m.density
  have hq : ∀ i, ContDiffOn ℝ 2 (q i) (c i).target := fun i => (m.smooth i).of_le (by simp)
  have hDisk (e : Fin 2) :
      (∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity η.val e z) =
        ∫ z in ball (0 : ℂ) 1, extDeriv (complexPotentialOneForm
          (fun w => Real.log (normalizationExceptionalWallCanonicalCubeDensity q e w))) z ![1, Complex.I] := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z _
    let a := normalizationExceptionalWallAffineLift e z
    let u := c a ∘ normalizationExceptionalWallAffineLift e
    have ha : a ∈ (c a).source := mem_chart_source V a
    have h := normalizationExceptionalWallCanonicalCubeDensity_curvature_pullback q hq m.positive m.transition e a z ha
    change extDeriv (complexPotentialOneForm
        (fun w => Real.log (normalizationExceptionalWallCanonicalCubeDensity q e w))) z =
      (η.val a (u z)).compContinuousLinearMap (fderiv ℝ u z) at h
    exact congrArg (fun f : ℂ [⋀^Fin 2]→L[ℝ] ℝ => f ![1, Complex.I]) h.symm
  change -(1 / (4 * Real.pi)) * (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1,
    normalizationExceptionalWallAreaDensity η.val e z) = -3
  rw [Fin.sum_univ_two, hDisk 0, hDisk 1]
  change wallHermitianCurvatureIntegral (normalizationExceptionalWallCanonicalCubeDensity q 0)
    (normalizationExceptionalWallCanonicalCubeDensity q 1) = -3
  obtain ⟨_, _, _, hDegree⟩ := hBranchComplexKummer_canonicalCube_liftedWallDegrees
  obtain ⟨E, hE, _⟩ := hDegree 0
  rw [normalizationExceptionalWall_canonicalCubeCurvatureIntegral_eq_degree E hE q hq m.positive m.transition, hE]
  norm_num

end

end Uniruledness.AbelianCover
