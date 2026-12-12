import Uniruledness.AbelianCover.NormalizationKahlerNegativePoint
import Uniruledness.AbelianCover.NormalizationOneOneDimensionFromAnalytification

/-!
# Scalar curvature obstruction from cotangent analytification
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
local instance kahlerAnalytificationCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity of cotangent analytification implies strictly negative
total scalar curvature for every Kähler metric on the normalization. -/
theorem normalizationKahlerScalarIntegral_neg_of_analytification_surjective
    (hSurj : Function.Surjective normalizationCotangentDerivedHOneAnalytification)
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
  have hDim := normalizationOneOne_finrank_eq_of_analytification_surjective H η hHPos hAssoc hSurj
  exact normalizationKahlerScalarIntegral_neg_of_finrank hDim k H η t w hwOne hwSupp hwSmooth hH hHPos hAssoc

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under surjectivity of cotangent analytification, every Kähler
metric has a point with strictly negative real Ricci trace. -/
theorem normalizationKahlerScalar_exists_negative_point_of_analytification_surjective
    (hSurj : Function.Surjective normalizationCotangentDerivedHOneAnalytification)
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
    (hHPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
    (hAssoc : ∀ i : Z, ∀ x ∈ (c i).target, ∀ j l : Fin 3, ∀ a v : ℂ,
      η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im) :
    ∃ q : Z, ∃ hq : c q q ∈ (c q).target,
      let x := c q q
      let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection (H q)) x
      letI : NormedAddCommGroup V := (H q x).toNormedAddCommGroup (hHPos q x hq)
      letI : SeminormedAddCommGroup V := (H q x).toSeminormedAddCommGroup (hHPos q x hq).posSemidef
      letI : InnerProductSpace ℂ V := (H q x).toInnerProductSpace (hHPos q x hq).posSemidef
      letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
      ∀ b : OrthonormalBasis (Fin 3) ℂ V,
        (∑ a : Fin 3 × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
          (kahlerRealOrthonormalFrame b a) (kahlerRealOrthonormalFrame b a)) < 0 := by
  have hDim := normalizationOneOne_finrank_eq_of_analytification_surjective H η hHPos hAssoc hSurj
  exact normalizationKahlerScalar_exists_negative_point_of_finrank hDim H η hH hHPos hAssoc

end

end Uniruledness.AbelianCover
