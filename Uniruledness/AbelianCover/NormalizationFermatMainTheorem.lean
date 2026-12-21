import Uniruledness.AbelianCover.NormalizationFermatExamples
import Uniruledness.AbelianCover.NormalizationFermatNativePSC
import Uniruledness.AbelianCover.NormalizationFermatKahlerObstruction
import Uniruledness.AbelianCover.NormalizationFermatKahlerExistence

/-!
# The higher-dimensional counterexamples in the article

The parameter m equals the complex dimension minus three. All fields
refer to the same projective example and its native manifold product.
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA
open Bundle ContinuousAlternatingMap MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff LinearAlgebra.Projectivization Manifold Matrix.Norms.Elementwise

noncomputable section

local instance mainToricIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance mainToricCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev W (m : ℕ) := Fin m → ℂ
private abbrev E (m : ℕ) := V × W m
private abbrev X (m : ℕ) := Z × T m
private abbrev I := Fin 3 × Fin 2
private abbrev J (m : ℕ) := Fin m × Fin 2
private abbrev ParameterField := RatFunc (KummerField (branchScrollGenericCubicRatios ℂ))

local instance mainCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance mainSmooth : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold
local instance mainPowerCharts (m : ℕ) : ChartedSpace (W m) (T m) := fermatPowerChartedSpace m
local instance mainPowerSmooth (m : ℕ) : IsManifold 𝓘(ℝ,W m) ω (T m) := fermatPower_isManifold m ℝ
local instance mainProductCharts (m : ℕ) : ChartedSpace (E m) (X m) := productSelfChartedSpace
local instance mainProductSmooth (m : ℕ) : IsManifold 𝓘(ℝ,E m) ω (X m) := productSelf_isManifold

private abbrev c (p : Z) := chartAt V p
private abbrev A {M Y L : Type*} [TopologicalSpace M] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : L → OpenPartialHomeomorph M Y) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart
private abbrev model (m : ℕ) : ((Fin 3 ⊕ Fin m) → ℂ) ≃L[ℂ] E m := productHermitianCoordinateEquiv ℂ 3 m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- The simultaneous properties of the constructed example in dimension
3 + m. Dominance of the indicated projective-line family supplies
uniruledness; canonical pairing and scalar curvature use its native
complex product atlas. -/
structure NormalizationFermatCounterexample (m : ℕ) : Prop where
  smoothProper : IsProper (normalizationFermatExampleMap m) ∧
    SmoothOfRelativeDimension (3 + m) (normalizationFermatExampleMap m)
  schemeConnected : ConnectedSpace (normalizationFermatExample m)
  projectiveConnected :
    ∃ (K : Type) (f : Fintype K) (d : DecidableEq K) (_ : Nonempty K),
      letI := f
      letI := d
      ∃ e : normalizationFermatExample m ⟶ polynomialProjectiveSpace K ℂ,
        IsClosedImmersion e ∧
        e ≫ polynomialProjectiveStructureMap K ℂ = normalizationFermatExampleMap m ∧
        Nonempty (projectiveComplexPointImage K e ≃ₜ X m) ∧
        PathConnectedSpace (projectiveComplexPointImage K e)
  dominantLine :
    ∃ (B : Subalgebra ℂ ParameterField) (_ : Algebra.FiniteType ℂ B),
      Algebra.trdeg ℂ B = 2 ∧
      ∃ f : normalizationFermatExampleLineDomain m B ⤏ normalizationFermatExample m,
        f.IsDominant
  nativePSC :
    ∃ g : NormalizationFermatSmoothRiemannianMetric m,
      ∀ (p : X m) (x : I ⊕ J m → ℝ),
        normalizationFermatNativeCoordinateBasis m x ∈ (chartAt (E m) p).target →
        positiveSmoothCoordinateMetricAt
          (riemannianMetricCoordinateMatrix g p (normalizationFermatNativeCoordinateBasis m)) x
  kahlerObstruction :
    ∃ F : FermatPowerConvexAtlas m,
      (kahlerChartClasses (C F) (A (C F))).Nonempty ∧
      ∀ (form : closedChartTwoForms (C F) (A (C F))),
        form ∈ realOneOneChartForms (C F) (A (C F)) →
        (∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x)) →
        ∃ (t : Finset Z) (w : t → Z → ℝ) (S : (Z × F.points) → E m → ℝ),
          (∀ i : t, ∀ x, 0 ≤ w i x) ∧
          (∀ x, ∑ i : t, w i x = 1) ∧
          (∀ i : t, tsupport (w i) ⊆ (c i).source) ∧
          (∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target) ∧
          (∀ i x, x ∈ (C F i).target → (2 + m + 1) • coordinateWedgeTwo
            ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix (model m) form i) x)
            (coordinateTwoFormPower (form.val i x) (2 + m)) =
            (S i x / 2) • coordinateTwoFormPower (form.val i x) (2 + m + 1)) ∧
          0 < normalizationFermatCanonicalIntersection F t w form ∧
          normalizationFermatProductScalarIntegral F t w form S < 0 ∧
          ∃ i x, x ∈ (C F i).target ∧ S i x < 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- All the required properties hold on each individual constructed example. -/
theorem normalizationFermatCounterexample (m : ℕ) : NormalizationFermatCounterexample m where
  smoothProper := normalizationFermatExample_smoothProper m
  schemeConnected := normalizationFermatExample_connectedSpace m
  projectiveConnected := normalizationFermatExample_projectiveConnectedModel m
  dominantLine := normalizationFermatExample_dominantLine m
  nativePSC := normalizationFermatPower_exists_nativePSC m
  kahlerObstruction := ⟨normalizationFermatExampleKahlerAtlas m,
    normalizationFermatExample_kahlerCone_nonempty (normalizationFermatExampleKahlerAtlas m),
    normalizationFermatExample_kahlerObstruction (normalizationFermatExampleKahlerAtlas m)⟩

/-- For every complex dimension n at least three, the article's concrete
construction is smooth, connected and projective, uniruled, and admits
a genuine positive-scalar-curvature Riemannian metric. Every Kähler form
has positive canonical intersection and strictly negative scalar integral. -/
theorem exists_normalizationFermat_counterexample (n : ℕ) (hn : 3 ≤ n) :
    ∃ m : ℕ, 3 + m = n ∧ NormalizationFermatCounterexample m :=
  ⟨n - 3, Nat.add_sub_of_le hn, normalizationFermatCounterexample (n - 3)⟩

end

end Uniruledness.AbelianCover
