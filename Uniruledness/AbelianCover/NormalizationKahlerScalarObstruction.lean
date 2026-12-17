import Uniruledness.AbelianCover.NormalizationAnalyticCotangentVertexAcyclic
import Uniruledness.AbelianCover.NormalizationKahlerScalarFromAnalytification
import Uniruledness.AbelianCover.NormalizationToricCechAnalytificationComparison

/-!
# The Kähler scalar-curvature obstruction on the constructed normalization
-/

namespace Uniruledness.AbelianCover

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
local instance : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c

/-- The actual derived cotangent analytification map is surjective. -/
theorem normalizationCotangentDerivedHOneAnalytification_surjective :
    Function.Surjective normalizationCotangentDerivedHOneAnalytification :=
  normalizationCotangentDerivedHOneAnalytification_surjective_of_regularCech
    normalizationToricPreimageCechAnalytification_surjective

/-- The real de Rham space of degree-two classes of type (1,1) has dimension 29. -/
theorem normalizationOneOne_finrank_eq
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    (hH : ∀ i x, x ∈ (c i).target → (H i x).PosDef)
    (hAssoc : ∀ i x, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a b : ℂ,
      η.val i x ![Pi.single j a, Pi.single l b] = (star a * H i x j l * b).im) :
    Module.finrank ℝ (realOneOneChartClasses c A) = 29 :=
  normalizationOneOne_finrank_eq_of_analytification_surjective
    H η hH hAssoc normalizationCotangentDerivedHOneAnalytification_surjective

/-- The total scalar curvature of a Kähler metric on the constructed threefold is negative. -/
theorem normalizationKahlerScalarIntegral_neg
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
          (Nat.factorial 3 : ℝ))) < 0 :=
  normalizationKahlerScalarIntegral_neg_of_analytification_surjective
    normalizationCotangentDerivedHOneAnalytification_surjective k H η t w hwOne hwSupp hwSmooth hH hHPos hAssoc

/-- Every Kähler metric on the constructed threefold has strictly negative scalar curvature somewhere. -/
theorem normalizationKahlerScalar_exists_negative_point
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
          (kahlerRealOrthonormalFrame b a) (kahlerRealOrthonormalFrame b a)) < 0 :=
  normalizationKahlerScalar_exists_negative_point_of_analytification_surjective
    normalizationCotangentDerivedHOneAnalytification_surjective H η hH hHPos hAssoc

end

end Uniruledness.AbelianCover
