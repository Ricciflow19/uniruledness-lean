import Uniruledness.AbelianCover.NormalizationWallAffinePeriod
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

/-- The period on the lifted exceptional wall. -/
def normalizationExceptionalWallDeRhamPeriod : AtlasDeRhamTwo c A → ℝ :=
  normalizationWallDeRhamPeriod normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt normalizationExceptionalWallAffineLift_inv

theorem normalizationExceptionalWallDeRhamPeriod_pos_of_kahler {a : AtlasDeRhamTwo c A}
    (ha : a ∈ kahlerChartClasses c A) : 0 < normalizationExceptionalWallDeRhamPeriod a :=
  normalizationWallDeRhamPeriod_pos_of_kahler normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt normalizationExceptionalWallAffineLift_inv
    normalizationExceptionalWallAffineLift_chart_fderiv_one_ne_zero ha

theorem normalizationExceptionalWallDeRhamPeriod_add (a b : AtlasDeRhamTwo c A) :
    normalizationExceptionalWallDeRhamPeriod (a + b) =
      normalizationExceptionalWallDeRhamPeriod a + normalizationExceptionalWallDeRhamPeriod b :=
  normalizationWallDeRhamPeriod_add normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt normalizationExceptionalWallAffineLift_inv a b

theorem normalizationExceptionalWallDeRhamPeriod_smul (r : ℝ) (a : AtlasDeRhamTwo c A) :
    normalizationExceptionalWallDeRhamPeriod (r • a) = r * normalizationExceptionalWallDeRhamPeriod a :=
  normalizationWallDeRhamPeriod_smul normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt normalizationExceptionalWallAffineLift_inv r a

/-- Integration on the lifted exceptional wall is a real linear functional. -/
def normalizationExceptionalWallDeRhamPeriodLinear : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ :=
  normalizationWallDeRhamPeriodLinear normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt normalizationExceptionalWallAffineLift_inv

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

/-- The analytic canonical line has normalized period minus one
on the lifted exceptional wall. -/
theorem normalizationCanonicalLineCurvatureClass_wallPeriod_eq_neg_one :
    -(1 / (4 * Real.pi)) * normalizationExceptionalWallDeRhamPeriod normalizationCanonicalLineCurvatureClass = -1 := by
  have h := normalizationCanonicalCubeCurvatureClass_wallPeriod_eq_neg_three
  rw [normalizationCanonicalCubeCurvatureClass_eq_three_smul, normalizationExceptionalWallDeRhamPeriod_smul] at h
  have hScaled : (3 : ℝ) *
      (-(1 / (4 * Real.pi)) * normalizationExceptionalWallDeRhamPeriod normalizationCanonicalLineCurvatureClass) =
      -3 := by
    rw [← mul_left_comm, h]
  linarith

end

end Uniruledness.AbelianCover
