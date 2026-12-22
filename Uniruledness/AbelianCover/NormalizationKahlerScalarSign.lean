import Uniruledness.AbelianCover.NormalizationScalarCanonicalCoordinates
import Uniruledness.AbelianCover.NormalizationThirdKahlerCoordinate

/-!
# The scalar-curvature sign from the analytic (1,1) dimension bound
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

local instance kahlerScalarSignCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Analytic real (1,1) dimension 29 forces strictly negative total
scalar curvature for every Kähler metric on Z. -/
theorem normalizationKahlerScalarIntegral_neg_of_finrank
    (hDim : Module.finrank ℝ (realOneOneChartClasses c A) = 29)
    (k : Fin 3) (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c (i : Z)).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c (i : Z)).symm x)) (c (i : Z)).target)
    (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
    (hHPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
    (hAssoc : ∀ i : Z, ∀ x ∈ (c i).target, ∀ j l : Fin 3, ∀ a v : ℂ,
      η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im) :
    let b := rayZeroNormalRealBasis k toricProjectiveRealBasis
    ∃ s : C(Z, ℝ),
      (∀ i x, x ∈ (c i).target →
        (3 : ℕ) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
          (coordinateTwoFormPower (η.val i x) 2) =
          (s ((c i).symm x) / 2) • coordinateTwoFormPower (η.val i x) 3) ∧
      (∑ i : t, ∫ x in (c (i : Z)).target, w i ((c (i : Z)).symm x) *
        ((s ((c (i : Z)).symm x) / 2) * coordinateTwoFormPower (η.val i x) 3 b /
          (Nat.factorial 3 : ℝ))) < 0 := by
  obtain ⟨R, hAdapted⟩ := normalizationExceptionalDivisorAtlas_exists_normalRefinement
  have hK := normalizationComplexPoints_kahlerClass_of_hermitian H η hHPos hAssoc
  obtain ⟨x, y, z, u, hx, hy, hz, hu, hClass⟩ := R.exists_positive_kahlerChernCoordinates_of_finrank
    hAdapted hDim hK
  exact R.kahlerScalarIntegral_neg_of_canonicalCoordinates k hAdapted H η t w hwOne hwSupp hwSmooth
    hH hHPos hAssoc x y z hx hy hz u hu hClass

end

end Uniruledness.AbelianCover
