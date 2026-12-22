import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing
import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamRestriction
import Uniruledness.AbelianCover.NormalizationCanonicalCurvatureAtlasComparison
import Uniruledness.AbelianCover.NormalizationKahlerIntegralPartition

/-!
# The total Kähler scalar integral in the toric curvature coordinates
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory MeasureTheory.Measure Uniruledness.AppendixA
open scoped BigOperators ComplexOrder ContDiff LinearAlgebra.Projectivization Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance scalarToric_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I

local instance scalarToric_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A (i j : Z) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pair a real degree-two class with the square of another class
using the finite smooth partition of the ordinary normalization atlas. -/
def normalizationCurvaturePairingLinearLeft
    (basis : Module.Basis (Fin 6) ℝ V) {μ : Measure V} [IsAddHaarMeasure μ]
    (t : Finset Z) (p : t → Z → ℝ) (hpOne : ∀ x, ∑ i : t, p i x = 1)
    (hpSupp : ∀ i : t, tsupport (p i) ⊆ (c (i : Z)).source)
    (hpSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((c (i : Z)).symm x)) (c (i : Z)).target)
    (a : AtlasDeRhamTwo c A) : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ := by
  let r := atlasDeRhamTwo_restrictLinear c A (fun i : t => (i : Z))
  let tChart := c ∘ (fun i : t => (i : Z))
  let tDerivative (i j : t) := A (i : Z) (j : Z)
  let hT (i j : t) (x : V) (hx : x ∈ ((tChart i).symm.trans (tChart j)).source) :=
    normalizationComplexPoints_chartTransition_analyticAt (i : Z) (j : Z) x hx
  exact (atlasDeRhamTwoCurvatureSquarePairingLinearLeft (μ := μ) basis tChart tDerivative p
    hpOne hpSupp hpSmooth (fun i j x hx => (hT i j x hx).contDiffAt)
    (fun i j x hx => (hT i j x hx).differentiableAt.hasFDerivAt) (r a)).comp r

set_option maxRecDepth 3072 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The total scalar integral is the ordinary curvature pairing
with the toric canonical cube coordinates (-3P+2H). -/
theorem normalizationComplexPoints_kahlerScalarIntegral_eq_toricCurvatureCoordinates
    (basis : Module.Basis (Fin 6) ℝ V) (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    {μ : Measure V} [IsAddHaarMeasure μ] (t : Finset Z) (p : t → Z → ℝ)
    (hpOne : ∀ x, ∑ i : t, p i x = 1)
    (hpSupp : ∀ i : t, tsupport (p i) ⊆ (c (i : Z)).source)
    (hpSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => p j ((c (i : Z)).symm x)) (c (i : Z)).target)
    (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
    (hHPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
    (hAssoc : ∀ i : Z, ∀ x ∈ (c i).target, ∀ j l : Fin 3, ∀ a d : ℂ,
      η.val i x ![Pi.single j a, Pi.single l d] = (star a * H i x j l * d).im) :
    let F := normalizationCurvaturePairingLinearLeft (μ := μ) basis t p hpOne hpSupp hpSmooth (Submodule.Quotient.mk η)
    ∃ s : C(Z, ℝ),
      (∀ i x, x ∈ (c i).target →
        (3 : ℕ) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
          (coordinateTwoFormPower (η.val i x) 2) =
          (s ((c i).symm x) / 2) • coordinateTwoFormPower (η.val i x) 3) ∧
      (∑ i : t, ∫ x in (c (i : Z)).target, p i ((c (i : Z)).symm x) *
        ((s ((c (i : Z)).symm x) / 2) * coordinateTwoFormPower (η.val i x) 3 basis /
          (Nat.factorial 3 : ℝ)) ∂μ) =
        (1 / 12 : ℝ) * ((-3 : ℤ) • F (normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨1, 0, 0⟩)) +
          (2 : ℤ) • F (normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨0, 0, 1⟩))) := by
  let m := normalizationCanonicalCubeReferenceMetric
  let F := normalizationCurvaturePairingLinearLeft (μ := μ) basis t p hpOne hpSupp hpSmooth (Submodule.Quotient.mk η)
  obtain ⟨s, hScalar, hIntegral⟩ :=
    normalizationComplexPoints_exists_globalScalarIntegral_eq_canonicalCubeCurvaturePairing_for_partition
      basis H m.density η.val (μ := μ) t p hpOne hpSupp hpSmooth hH (fun i => (m.smooth i).of_le (by simp))
      hHPos m.positive m.transition (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η))
      (closedChartTwoForms_closed η) hAssoc (smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η))
  refine ⟨s, hScalar, hIntegral.trans ?_⟩
  change (1 / 12 : ℝ) * F normalizationCanonicalCubeCurvatureClass =
    (1 / 12 : ℝ) * ((-3 : ℤ) • F (normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨1, 0, 0⟩)) +
      (2 : ℤ) • F (normalizationToricDivisorCurvatureClassOrdinary (liftCoordinates ⟨0, 0, 1⟩)))
  rw [normalizationCanonicalCubeCurvatureClass_ordinary_coordinates, F.map_add, map_zsmul, map_zsmul]

end

end Uniruledness.AbelianCover
