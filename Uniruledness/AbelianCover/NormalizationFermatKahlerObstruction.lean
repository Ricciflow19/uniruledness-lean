import Uniruledness.AbelianCover.NormalizationFermatProductScalarIntegral
import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.FermatComplexPathConnected

/-!
# Canonical intersection positivity and negative total Kähler scalar curvature
# for every constructed dimension
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ComplexOrder ContDiff LinearAlgebra.Projectivization Manifold Matrix.Norms.Elementwise

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W (m : ℕ) := Fin m → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev E (m : ℕ) := V × W m
private abbrev P (m : ℕ) := Fin 3 ⊕ Fin m

local instance exampleKahlerProjectiveHausdorff (I : Type) [Fintype I] : T2Space (ℙ ℂ (I → ℂ)) :=
  Uniruledness.AppendixA.complexProjectivization_t2Space I
local instance exampleKahlerCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance exampleKahlerRealAnalytic : IsManifold (𝓘(ℝ,V)) ω Z := normalizationComplexPoints_isRealManifold
local instance exampleKahlerRealSmooth : IsManifold (𝓘(ℝ,V)) ∞ Z := IsManifold.of_le (n := ω) le_top
local instance exampleKahlerBasePath : PathConnectedSpace Z := normalizationComplexPoints_pathConnected
local instance exampleKahlerFermatPath : PathConnectedSpace fermatProjectiveComplexCurve :=
  fermatProjectiveComplexCurve_pathConnectedSpace

private abbrev c (p : Z) := chartAt V p
private abbrev A {X Y I : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : I → OpenPartialHomeomorph X Y) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart
private abbrev model (m : ℕ) : (P m → ℂ) ≃L[ℂ] E m := productHermitianCoordinateEquiv ℂ 3 m

/-- A fixed finite convex refinement of the actual Fermat translation atlas
is available in every constructed dimension. -/
def normalizationFermatExampleKahlerAtlas (m : ℕ) : FermatPowerConvexAtlas m :=
  Classical.choice (exists_fermatPowerConvexAtlas m)

/-- The canonical first-Chern-class intersection pairing in the
real de Rham normalization of the Hermitian line curvature. -/
def normalizationFermatCanonicalIntersection {m : ℕ} (F : FermatPowerConvexAtlas m)
    (t : Finset Z) (w : t → Z → ℝ) (form : closedChartTwoForms (C F) (A (C F))) : ℝ :=
  -normalizationFermatProductCanonicalIntegral F t w form / (4 * Real.pi)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized canonical intersection depends only on the de Rham class. -/
theorem normalizationFermatCanonicalIntersection_eq_of_classes_eq {m : ℕ} (F : FermatPowerConvexAtlas m)
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target)
    (form other : closedChartTwoForms (C F) (A (C F)))
    (hClass : (Submodule.Quotient.mk form : AtlasDeRhamTwo (C F) (A (C F))) = Submodule.Quotient.mk other) :
    normalizationFermatCanonicalIntersection F t w form = normalizationFermatCanonicalIntersection F t w other := by
  have hPair : normalizationFermatProductCanonicalIntegral F t w form =
      normalizationFermatProductCanonicalIntegral F t w other :=
    normalizationFermatProductCurvatureIntegral_eq_of_classes_eq F t w hwOne hwSupp hwSmooth _ _ _ _ rfl hClass
  unfold normalizationFermatCanonicalIntersection
  rw [hPair]

/-- The canonical intersection is positive for every Kähler class on
the actual products, with any finite smooth subordinate partition. -/
theorem normalizationFermatCanonicalIntersection_pos {m : ℕ} (F : FermatPowerConvexAtlas m)
    (o : Z) (q : T m) (form : closedChartTwoForms (C F) (A (C F)))
    (hform : (Submodule.Quotient.mk form : AtlasDeRhamTwo (C F) (A (C F))) ∈ kahlerChartClasses (C F) (A (C F)))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target) :
    0 < normalizationFermatCanonicalIntersection F t w form :=
  div_pos (neg_pos.mpr (normalizationFermatProductCanonicalIntegral_neg F o q form hform
    t w hwOne hwSupp hwSmooth)) (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every concrete product, every actual closed positive (1,1) form
has both the strictly positive canonical intersection and strictly
negative total scalar integral. Its scalar coefficient is negative at
some point of the manifold. The partition and curvature coefficient
are constructed from the given Kähler form and native charts. -/
theorem normalizationFermatExample_kahlerObstruction {m : ℕ}
    (F : FermatPowerConvexAtlas m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x)) :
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
      ∃ i x, x ∈ (C F i).target ∧ S i x < 0 := by
  classical
  let o : Z := Classical.choice (inferInstance : Nonempty Z)
  let q : T m := Classical.choice (inferInstance : Nonempty (T m))
  have hCover : (univ : Set Z) ⊆ ⋃ i : Z, (c i).source :=
    fun z _ => mem_iUnion_of_mem z (mem_chart_source V z)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i : Z => (c i).source)
    (fun i => (c i).open_source) hCover
  have hCover' : (univ : Set Z) ⊆ ⋃ i : t, (c i).source := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hz)
    obtain ⟨hit,hiz⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i,hit⟩ hiz
  obtain ⟨w,hwNonneg,hwOne,hwSupp,hwSmooth⟩ := exists_finite_smooth_chart_partition
    (fun i : t => c i.val) (fun i => IsManifold.chart_mem_maximalAtlas i.val) hCover'
  have hClass : (Submodule.Quotient.mk form : AtlasDeRhamTwo (C F) (A (C F))) ∈ kahlerChartClasses (C F) (A (C F)) :=
    ⟨form,hJ,hPos,rfl⟩
  obtain ⟨S,hS,hNeg⟩ := normalizationFermatProduct_exists_scalarIntegral_neg
    F o q form hJ hPos t w hwOne hwSupp hwSmooth
  exact ⟨t,w,S,hwNonneg,hwOne,hwSupp,hwSmooth,hS,
    normalizationFermatCanonicalIntersection_pos F o q form hClass t w hwOne hwSupp hwSmooth,
    hNeg,normalizationFermatProduct_kahlerScalar_exists_negative_point F o q form hJ hPos S hS⟩

end

end Uniruledness.AbelianCover
