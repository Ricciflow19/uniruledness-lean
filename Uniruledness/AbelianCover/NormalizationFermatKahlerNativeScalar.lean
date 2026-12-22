import Uniruledness.AbelianCover.NormalizationFermatKahlerTotalScalarIdentity
import Uniruledness.AbelianCover.KahlerScalarCoordinateOnAtlasModel

/-!
# Negative native Levi–Civita scalar curvature for every Kähler form
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev W (m : ℕ) := Fin m → ℂ
private abbrev E (m : ℕ) := V × W m
private abbrev P (m : ℕ) := Fin 3 ⊕ Fin m

local instance nativeScalarCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (p : Z) := chartAt V p
private abbrev A {M Y I : Type*} [TopologicalSpace M] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : I → OpenPartialHomeomorph M Y) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart
private abbrev model (m : ℕ) : (P m → ℂ) ≃L[ℂ] E m := productHermitianCoordinateEquiv ℂ 3 m

/-- The scalar curvature of the Kähler form in real linear coordinates,
using the same coordinate convention as the positive scalar curvature metric. -/
def normalizationFermatKahlerNativeScalar {m : ℕ}
    (F : FermatPowerConvexAtlas m) (form : closedChartTwoForms (C F) (A (C F)))
    (D : (P m × Fin 2 → ℝ) ≃L[ℝ] (P m → ℂ)) (i : Z × F.points) (x : E m) : ℝ :=
  let e := model m
  let g := kahlerRealCoordinateMetric D (atlasKahlerHermitianMatrix e form i ∘ e)
  coordinateScalarCurvature g (coordinateChristoffel g) (D.symm (e.symm x))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native scalar curvature satisfies the Ricci wedge identity at every
point of every actual product chart. -/
theorem normalizationFermatKahlerNativeScalar_wedge {m : ℕ}
    (F : FermatPowerConvexAtlas m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (D : (P m × Fin 2 → ℝ) ≃L[ℝ] (P m → ℂ)) :
    ∀ i x, x ∈ (C F i).target → (2 + m + 1) • coordinateWedgeTwo
      ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix (model m) form i) x)
      (coordinateTwoFormPower (form.val i x) (2 + m)) =
      (normalizationFermatKahlerNativeScalar F form D i x / 2) •
        coordinateTwoFormPower (form.val i x) (2 + m + 1) := by
  obtain ⟨t,w,S,_,_,_,_,hS,_,_,_⟩ := normalizationFermatExample_kahlerObstruction F form hJ hPos
  have hDim : Fintype.card (P m) = 2 + m + 1 := by simp; omega
  intro i x hx
  have hEq : S i x = normalizationFermatKahlerNativeScalar F form D i x :=
    atlasKahlerScalarWedge_eq_coordinateScalarCurvature (2 + m) hDim (model m) D
      form hJ hPos i x hx (S i x) (hS i x hx)
  rw [← hEq]
  exact hS i x hx

/-- The integral of the actual coordinate scalar curvature satisfies the
canonical intersection formula for every admissible partition and every
real linear coordinate basis. -/
theorem normalizationFermatTotalNativeScalar_eq_canonicalIntersection {m : ℕ}
    (F : FermatPowerConvexAtlas m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (D : (P m × Fin 2 → ℝ) ≃L[ℝ] (P m → ℂ))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target) :
    normalizationFermatTotalScalarCurvature F t w form (normalizationFermatKahlerNativeScalar F form D) =
      -(4 * Real.pi) / ((2 + m).factorial : ℝ) * normalizationFermatCanonicalIntersection F t w form :=
  normalizationFermatTotalScalarCurvature_eq_canonicalIntersection F form hJ hPos t w hwOne hwSupp hwSmooth
    _ (normalizationFermatKahlerNativeScalar_wedge F form hJ hPos D)

/-- The total Levi–Civita scalar curvature is strictly negative. -/
theorem normalizationFermatTotalNativeScalar_neg {m : ℕ} (F : FermatPowerConvexAtlas m)
    (o : Z) (q : Fin m → fermatProjectiveComplexCurve) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (D : (P m × Fin 2 → ℝ) ≃L[ℝ] (P m → ℂ))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target) :
    normalizationFermatTotalScalarCurvature F t w form (normalizationFermatKahlerNativeScalar F form D) < 0 :=
  normalizationFermatTotalScalarCurvature_neg F o q form hJ hPos t w hwOne hwSupp hwSmooth
    _ (normalizationFermatKahlerNativeScalar_wedge F form hJ hPos D)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual closed positive (1,1) form on every product has
strictly negative real coordinate Levi–Civita scalar curvature at some
point. The result uses the same scalar-curvature definition as the PSC
metric and holds in any real linear coordinate basis. -/
theorem normalizationFermatExample_kahlerNativeScalar_exists_negative_point {m : ℕ}
    (F : FermatPowerConvexAtlas m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (D : (P m × Fin 2 → ℝ) ≃L[ℝ] (P m → ℂ)) :
    ∃ (i : Z × F.points) (x : E m), x ∈ (C F i).target ∧
      let e := model m
      let g := kahlerRealCoordinateMetric D (atlasKahlerHermitianMatrix e form i ∘ e)
      coordinateScalarCurvature g (coordinateChristoffel g) (D.symm (e.symm x)) < 0 := by
  obtain ⟨t,w,S,_,_,_,_,hS,_,_,⟨i,x,hx,hs⟩⟩ :=
    normalizationFermatExample_kahlerObstruction F form hJ hPos
  have hDim : Fintype.card (P m) = 2 + m + 1 := by simp; omega
  have hEq := atlasKahlerScalarWedge_eq_coordinateScalarCurvature (2 + m) hDim (model m) D
    form hJ hPos i x hx (S i x) (hS i x hx)
  exact ⟨i,x,hx,lt_of_eq_of_lt hEq.symm hs⟩

end

end Uniruledness.AbelianCover
