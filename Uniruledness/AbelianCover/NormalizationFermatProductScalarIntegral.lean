import Uniruledness.AbelianCover.NormalizationFermatProductCanonicalPairing
import Uniruledness.AbelianCover.KahlerScalarWedgeOnAtlasModel

/-!
# Negative total Kähler scalar curvature on the higher-dimensional examples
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

local instance fermatScalar_normalizationChartedSpace : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A {X Y I : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : I → OpenPartialHomeomorph X Y) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart

private abbrev model (m : ℕ) : (P m → ℂ) ≃L[ℂ] E m := productHermitianCoordinateEquiv ℂ 3 m

/-- The finite-chart expression for the normalized total scalar curvature. -/
def normalizationFermatProductScalarIntegral {m : ℕ} (F : FermatPowerConvexAtlas m)
    (t : Finset Z) (w : t → Z → ℝ) (form : closedChartTwoForms (C F) (A (C F)))
    (S : (Z × F.points) → E m → ℝ) : ℝ :=
  let b := normalizationFermatProductIntegrationBasis m
  let μ := (volume : Measure V).prod (volume : Measure (W m))
  let p := productChartWeight w F.partition.weight
  ∑ i : t × F.points, ∫ x in (C F ((i.1 : Z), i.2)).target,
    p i ((C F ((i.1 : Z), i.2)).symm x) *
      ((S ((i.1 : Z), i.2) x / 2) * coordinateTwoFormPower (form.val ((i.1 : Z), i.2) x) (2 + m + 1) b /
        ((2 + m + 1).factorial : ℝ)) ∂μ

set_option maxHeartbeats 21000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Every Kähler metric on the normalization times a Fermat power has
strictly negative total scalar curvature. -/
theorem normalizationFermatProduct_exists_scalarIntegral_neg {m : ℕ} (F : FermatPowerConvexAtlas m)
    (o : Z) (q : T m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target) :
    ∃ S : (Z × F.points) → E m → ℝ,
      (∀ i x, x ∈ (C F i).target → (2 + m + 1) • coordinateWedgeTwo
        ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix (model m) form i) x)
        (coordinateTwoFormPower (form.val i x) (2 + m)) =
        (S i x / 2) • coordinateTwoFormPower (form.val i x) (2 + m + 1)) ∧
      normalizationFermatProductScalarIntegral F t w form S < 0 := by
  classical
  let k := 2 + m
  let b := normalizationFermatProductIntegrationBasis m
  let μ := (volume : Measure V).prod (volume : Measure (W m))
  let s (i : t × F.points) : Z × F.points := (i.1, i.2)
  let e := C F ∘ s
  let p := productChartWeight w F.partition.weight
  let H := atlasKahlerHermitianMatrix (model m) form
  have hDim : Fintype.card (P m) = k + 1 := by
    simp [k]
    omega
  have hExists (i : Z × F.points) (x : E m) (hx : x ∈ (C F i).target) :=
    exists_atlasKahlerScalarWedge k hDim (model m) form hJ hPos i x hx
  let S (i : Z × F.points) (x : E m) := if hx : x ∈ (C F i).target then (hExists i x hx).choose else 0
  have hW (i : Z × F.points) (x : E m) (hx : x ∈ (C F i).target) :
      (k + 1) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
        (coordinateTwoFormPower (form.val i x) k) =
        (S i x / 2) • coordinateTwoFormPower (form.val i x) (k + 1) := by
    dsimp only [S]
    rw [dite_eq_left hx]
    exact (hExists i x hx).choose_spec
  refine ⟨S, hW, ?_⟩
  let f := normalizationFermatProductCanonicalFrameFactor F
  let g := atlasKahlerCanonicalMetric (model m) form hJ hPos f
    (normalizationFermatProductCanonicalFrameFactor_eq_inv_det F)
  let D := normalizationFermatProductCanonicalMetricCurvature F g
  have hD (i : Z × F.points) (x : E m) (hx : x ∈ (C F i).target) :
      D.val i x = -hermitianLogDeterminantCurvature (H i) x :=
    atlasKahlerCanonicalMetric_curvature_eq_neg (model m) form hJ hPos f
      (normalizationFermatProductCanonicalFrameFactor_eq_inv_det F) i x hx
  have hPair : normalizationFermatProductCurvatureIntegral F t w D form =
      normalizationFermatProductCanonicalIntegral F t w form :=
    normalizationFermatProductCurvatureIntegral_eq_of_classes_eq F t w hwOne hwSupp hwSmooth _ _ _ _
      (normalizationFermatProductCanonicalMetricCurvature_class_eq F g) rfl
  have hNeg := normalizationFermatProductCanonicalIntegral_neg F o q form ⟨form, hJ, hPos, rfl⟩
    t w hwOne hwSupp hwSmooth
  let B (i : t × F.points) (x : E m) := coordinateTwoFormPower (form.val (s i) x) k
  let L (i : t × F.points) (x : E m) := coordinateWedgeTwoLinearLeft (B i x)
  have hDet : normalizationFermatProductScalarIntegral F t w form S =
      (-1 / (2 * (k.factorial : ℝ))) * ∑ i : t × F.points, ∫ x in (e i).target,
        p i ((e i).symm x) * L i x (hermitianLogDeterminantCurvature (H (s i)) x) b ∂μ :=
    finiteAtlasKahlerScalarIntegral_eq_determinantCurvaturePairing k b e p (H ∘ s)
      (form.val ∘ s) (S ∘ s) μ (fun i x hx => hW (s i) x hx)
  have hSum : (∑ i : t × F.points, ∫ x in (e i).target,
        p i ((e i).symm x) * L i x (hermitianLogDeterminantCurvature (H (s i)) x) b ∂μ) =
      -normalizationFermatProductCurvatureIntegral F t w D form := by
    unfold normalizationFermatProductCurvatureIntegral atlasCurvaturePowerIntegral
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_neg]
    apply setIntegral_congr_fun (e i).open_target.measurableSet
    intro x hx
    change _ = -(p i ((e i).symm x) * L i x (D.val (s i) x) b)
    rw [hD (s i) x hx, map_neg, ContinuousAlternatingMap.neg_apply, mul_neg, neg_neg]
  rw [hDet, hSum, hPair]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (neg_pos.mpr hNeg)

set_option backward.isDefEq.respectTransparency false in
/-- The Kähler volume is positive in the fixed product integration basis. -/
theorem normalizationFermatProduct_kahlerVolume_pos {m : ℕ} (F : FermatPowerConvexAtlas m)
    (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (i : Z × F.points) (x : E m) (hx : x ∈ (C F i).target) :
    0 < coordinateTwoFormPower (form.val i x) (2 + m + 1) (normalizationFermatProductIntegrationBasis m) := by
  let order := (finCongr (Nat.add_right_comm 2 1 m).symm).trans finSumFinEquiv.symm
  let H := atlasKahlerHermitianMatrix (model m) form i x
  let a := kahlerFormInCoordinates (model m) (form.val i x)
  have hP := atlasKahlerHermitianMatrix_posDef (model m) form hJ hPos i x hx
  have hA := hermitianMatrixFromKahlerForm_assoc a
    (kahlerFormInCoordinates_invariant (model m) _ (hJ i x hx))
  have h := hermitianCoordinateTopWedge_apply_standard order H a hP hA
  rw [← standardHermitianRealBasis_apply_eq_planeOrderedFrame] at h
  change coordinateTwoFormPower
      ((form.val i x).compContinuousLinearMap ((productHermitianCoordinateEquiv ℝ 3 m).toContinuousLinearMap))
      (2 + m + 1) (standardHermitianRealBasis order) = _ at h
  rw [coordinateTwoFormPower_pullback] at h
  change coordinateTwoFormPower (form.val i x) (2 + m + 1)
    (productHermitianCoordinateEquiv ℝ 3 m ∘ ⇑(standardHermitianRealBasis order)) = _ at h
  rw [← productHermitianRealBasisOfDim_apply_eq_map (Nat.add_right_comm 2 1 m)] at h
  have h' : coordinateTwoFormPower (form.val i x) (2 + m + 1) (normalizationFermatProductIntegrationBasis m) =
      ((2 + m + 1).factorial : ℝ) * H.det.re := h
  exact h'.symm ▸ mul_pos (by positivity) (positiveHermitianDeterminant_re_pos hP)

local instance fermatScalar_projectiveHausdorff (I : Type) [Fintype I] : T2Space (ℙ ℂ (I → ℂ)) :=
  Uniruledness.AppendixA.complexProjectivization_t2Space I
local instance fermatScalar_normalizationRealAnalytic : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationComplexPoints_isRealManifold
local instance fermatScalar_normalizationRealSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- A scalar coefficient satisfying the Kähler wedge formula is
strictly negative at some point of every constructed product. -/
theorem normalizationFermatProduct_kahlerScalar_exists_negative_point {m : ℕ} (F : FermatPowerConvexAtlas m)
    (o : Z) (q : T m) (form : closedChartTwoForms (C F) (A (C F)))
    (hJ : form ∈ realOneOneChartForms (C F) (A (C F)))
    (hPos : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (form.val i x))
    (S : (Z × F.points) → E m → ℝ)
    (hS : ∀ i x, x ∈ (C F i).target → (2 + m + 1) • coordinateWedgeTwo
      ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (atlasKahlerHermitianMatrix (model m) form i) x)
      (coordinateTwoFormPower (form.val i x) (2 + m)) =
      (S i x / 2) • coordinateTwoFormPower (form.val i x) (2 + m + 1)) :
    ∃ i x, x ∈ (C F i).target ∧ S i x < 0 := by
  classical
  have hCover : (univ : Set Z) ⊆ ⋃ i : Z, (c i).source :=
    fun z _ => mem_iUnion_of_mem z (mem_chart_source V z)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : Z => (c i).source)
    (fun i => (c i).open_source) hCover
  have hCover' : (univ : Set Z) ⊆ ⋃ i : t, (c i).source := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hz)
    obtain ⟨hit, hiz⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, hit⟩ hiz
  obtain ⟨w, hwNonneg, hwOne, hwSupp, hwSmooth⟩ :=
    exists_finite_smooth_chart_partition (fun i : t => c i.val)
      (fun i => IsManifold.chart_mem_maximalAtlas i.val) hCover'
  obtain ⟨U, hU, hNeg⟩ :=
    normalizationFermatProduct_exists_scalarIntegral_neg F o q form hJ hPos t w hwOne hwSupp hwSmooth
  by_contra! hn
  unfold normalizationFermatProductScalarIntegral at hNeg
  refine (not_lt_of_ge (Finset.sum_nonneg fun i _ => ?_)) hNeg
  apply setIntegral_nonneg (C F ((i.1 : Z), i.2)).open_target.measurableSet
  intro x hx
  let j : Z × F.points := (i.1, i.2)
  have hV := normalizationFermatProduct_kahlerVolume_pos F form hJ hPos j x hx
  have hTop : coordinateTwoFormPower (form.val j x) (2 + m + 1) ≠ 0 := by
    intro h
    rw [h, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hV
    exact (lt_irrefl (0 : ℝ)) hV
  have hEq : U j x = S j x :=
    kahlerScalarWedge_coefficient_unique _ hTop ((hU j x hx).symm.trans (hS j x hx))
  change 0 ≤ productChartWeight w F.partition.weight i ((C F j).symm x) *
    ((U j x / 2) * coordinateTwoFormPower (form.val j x) (2 + m + 1)
      (normalizationFermatProductIntegrationBasis m) / ((2 + m + 1).factorial : ℝ))
  rw [hEq]
  exact mul_nonneg (mul_nonneg (hwNonneg i.1 _) (F.partition.weight_nonneg i.2 _))
    (div_nonneg (mul_nonneg (div_nonneg (hn j x hx) (by norm_num)) hV.le) (by positivity))

end

end Uniruledness.AbelianCover
