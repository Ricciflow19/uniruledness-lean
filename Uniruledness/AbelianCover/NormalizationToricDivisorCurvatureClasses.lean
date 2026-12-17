import Uniruledness.AbelianCover.HermitianLineCurvatureClassTensor
import Uniruledness.AbelianCover.NormalizationCanonicalCorrectionCurvature
import Uniruledness.AbelianCover.ToricComplexCartierCocycle

/-!
# Real curvature classes of pulled-back toric divisor lines
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped ContDiff LinearAlgebra.Projectivization Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance divisorCurvature_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I

local instance divisorCurvature_charted : ChartedSpace V Z := normalizationCanonicalCorrectionChartedSpace

local instance divisorCurvature_realAnalytic : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationCanonicalCorrectionAtlas_isRealManifold

local instance divisorCurvature_realSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top

private abbrev C := normalizationCanonicalCorrectionChart
private abbrev c (i : Z) := chartAt V i
private abbrev A (i j : Z) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x
private abbrev P (i : Z) := normalizationChartVertexProjection (C i).ambient
private abbrev b (i : Z) := (C i).ambient.baseIndex

/-- The chart transition of the pullback of an invariant toric divisor line. -/
def normalizationToricDivisorTransition (d : InvariantDivisor) (i j : Z) (x : V) : ℂ :=
  toricComplexDivisorFrameChange d (b i) (b j) (P i x)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In correction coordinates the toric vertex map gives the actual projection. -/
theorem correctionChartVertexProjection_eq (i p : Z) (hi : p ∈ (c i).source) :
    toricComplexVertexMap (b i) (P i (c i p)) = normalizationComplexProjection p := by
  have hx : c i p ∈ (C i).ambient.chart.target :=
    (C i).domain_subset ((C i).target_subset_domain ((c i).map_source hi))
  rw [normalizationChartVertexProjection_vertexMap (C i).ambient (c i p) hx]
  exact congrArg normalizationComplexProjection ((c i).left_inv hi)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The toric frame change is holomorphic and nonvanishing on a correction overlap. -/
theorem normalizationToricDivisorTransition_analyticAt_ne_zero (d : InvariantDivisor)
    (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ (normalizationToricDivisorTransition d i j) x ∧ normalizationToricDivisorTransition d i j x ≠ 0 := by
  let p := (c i).symm x
  have hSrc : x ∈ (c i).target ∧ p ∈ (c j).source := hx
  have hi : p ∈ (c i).source := (c i).map_target hSrc.1
  have hI : x ∈ (C i).ambient.chart.target := (C i).domain_subset ((C i).target_subset_domain hSrc.1)
  have hInv : c i p = x := (c i).right_inv hSrc.1
  have hBase : toricComplexVertexMap (b i) (P i x) =
      toricComplexVertexMap (b j) (P j (c j p)) := by
    rw [← hInv, correctionChartVertexProjection_eq i p hi, correctionChartVertexProjection_eq j p hSrc.2]
  obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation (b i) (b j) (P i x) (P j (c j p)) hBase
  obtain ⟨hA, hE⟩ := toricComplexDivisorFrameChange_eq_evaluation d (b i) (b j) (P i x) e he
  refine ⟨hA.comp (normalizationChartVertexProjection_analyticAt (C i).ambient x hI), ?_⟩
  change toricComplexDivisorFrameChange d (b i) (b j) (P i x) ≠ 0
  rw [hE]
  exact inv_ne_zero (((divisorUnitCocycle ℂ d).unit (b i) (b j)).isUnit.map e).ne_zero

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationToricDivisorTransition_cocycle (d : InvariantDivisor)
    (i j k p : Z) (hi : p ∈ (c i).source) (hj : p ∈ (c j).source) (hk : p ∈ (c k).source) :
    normalizationToricDivisorTransition d i k (c i p) =
      normalizationToricDivisorTransition d j k (c j p) * normalizationToricDivisorTransition d i j (c i p) :=
  toricComplexDivisorFrameChange_cocycle d (b i) (b j) (b k)
    (P i (c i p)) (P j (c j p)) (P k (c k p))
    ((correctionChartVertexProjection_eq i p hi).trans (correctionChartVertexProjection_eq j p hj).symm)
    ((correctionChartVertexProjection_eq i p hi).trans (correctionChartVertexProjection_eq k p hk).symm)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each toric divisor line pulled back to the normalization admits
a smooth positive Hermitian metric. -/
def normalizationToricDivisorReferenceMetric (d : InvariantDivisor) :
    ChartHermitianLineMetric c (normalizationToricDivisorTransition d) := by
  let h := exists_smoothHolomorphicLineReferenceDensity (normalizationToricDivisorTransition d)
    (fun i j x hx => (normalizationToricDivisorTransition_analyticAt_ne_zero d i j x hx).1)
    (fun i j x hx => (normalizationToricDivisorTransition_analyticAt_ne_zero d i j x hx).2)
    (normalizationToricDivisorTransition_cocycle d)
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

private theorem correctionChart_hasFDerivAt (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x :=
  (normalizationCanonicalCorrectionCharts_transition_analyticAt i j x hx).differentiableAt.hasFDerivAt

/-- The real curvature class of a toric divisor line pulled back to the normalization. -/
def normalizationToricDivisorCurvatureClass (d : InvariantDivisor) : AtlasDeRhamTwo c A :=
  Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A (normalizationToricDivisorTransition d)
    normalizationCanonicalCorrectionCharts_transition_analyticAt correctionChart_hasFDerivAt
    (fun i j x hx => (normalizationToricDivisorTransition_analyticAt_ne_zero d i j x hx).1)
    (fun i j x hx => (normalizationToricDivisorTransition_analyticAt_ne_zero d i j x hx).2)
    (normalizationToricDivisorReferenceMetric d))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Real curvature classes add when the base toric divisors add. -/
theorem normalizationToricDivisorCurvatureClass_add (d d' : InvariantDivisor) :
    normalizationToricDivisorCurvatureClass (d + d') =
      normalizationToricDivisorCurvatureClass d + normalizationToricDivisorCurvatureClass d' := by
  let hT := normalizationCanonicalCorrectionCharts_transition_analyticAt
  let hA := correctionChart_hasFDerivAt
  let h := normalizationToricDivisorTransition_analyticAt_ne_zero
  let m := normalizationToricDivisorReferenceMetric
  let g := normalizationToricDivisorTransition
  let G (i j : Z) (x : V) := g d i j x * g d' i j x
  have hTensor := chartHermitianLineMetric_curvatureClass_tensor c A hT hA
    (fun i j x hx => (h d i j x hx).1) (fun i j x hx => (h d i j x hx).2)
    (fun i j x hx => (h d' i j x hx).1) (fun i j x hx => (h d' i j x hx).2) (m d) (m d')
  have hFrame (i j p : Z) (hi : p ∈ (c i).source) (hj : p ∈ (c j).source) :
      G i j (c i p) * (1 : ℂ) = 1 * g (d + d') i j (c i p) := by
    rw [mul_one, one_mul]
    exact (toricComplexDivisorFrameChange_add d d' (b i) (b j) (P i (c i p)) (P j (c j p))
      ((correctionChartVertexProjection_eq i p hi).trans (correctionChartVertexProjection_eq j p hj).symm)).symm
  refine Eq.trans ?_ hTensor
  exact chartHermitianLineMetric_curvatureClass_eq_of_changeFrame (f := fun _ _ => 1) A hT hA
    (fun i j x hx => ((h d i j x hx).1).mul ((h d' i j x hx).1))
    (fun i j x hx => mul_ne_zero (h d i j x hx).2 (h d' i j x hx).2)
    (fun i j x hx => (h (d + d') i j x hx).1) (fun i j x hx => (h (d + d') i j x hx).2)
    (fun _ _ _ => analyticAt_const) (fun _ _ _ => one_ne_zero) hFrame ((m d).tensor (m d')) (m (d + d'))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real curvature class of the analytic canonical cube equals
the curvature class of the pullback of the toric correction divisor. -/
theorem normalizationToricDivisorCurvatureClass_canonicalCube :
    normalizationToricDivisorCurvatureClass canonicalCubeBaseDivisor =
      normalizationCorrectionAnalyticCubeCurvatureClass := by
  refine Eq.trans ?_ normalizationCorrectionCartierCubeCurvatureClass_eq
  exact chartHermitianLineMetric_curvatureClass_eq c A (normalizationToricDivisorTransition canonicalCubeBaseDivisor)
    normalizationCanonicalCorrectionCharts_transition_analyticAt correctionChart_hasFDerivAt
    (fun i j x hx => (normalizationToricDivisorTransition_analyticAt_ne_zero canonicalCubeBaseDivisor i j x hx).1)
    (fun i j x hx => (normalizationToricDivisorTransition_analyticAt_ne_zero canonicalCubeBaseDivisor i j x hx).2)
    (normalizationToricDivisorReferenceMetric canonicalCubeBaseDivisor) normalizationCorrectionCartierCubeMetric

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A principal toric divisor pulls back to the zero real curvature class. -/
theorem normalizationToricDivisorCurvatureClass_principal (m : Character) :
    normalizationToricDivisorCurvatureClass (principalCharacterCoefficients m) = 0 := by
  let d := principalCharacterCoefficients m
  let g := normalizationToricDivisorTransition d
  let M : ChartHermitianLineMetric c g :=
    { density := fun _ _ => 1
      smooth := fun _ => contDiffOn_const
      positive := fun _ _ _ => zero_lt_one
      transition := by
        intro i j p hi hj
        have hG : g i j (c i p) = 1 :=
          toricComplexDivisorFrameChange_principal m (b i) (b j) (P i (c i p)) (P j (c j p))
            ((correctionChartVertexProjection_eq i p hi).trans (correctionChartVertexProjection_eq j p hj).symm)
        rw [hG]
        norm_num }
  let hT := normalizationCanonicalCorrectionCharts_transition_analyticAt
  let hA := correctionChart_hasFDerivAt
  let hg i j x hx := (normalizationToricDivisorTransition_analyticAt_ne_zero d i j x hx).1
  let hg₀ i j x hx := (normalizationToricDivisorTransition_analyticAt_ne_zero d i j x hx).2
  let η := chartHermitianLineMetricCurvature c A g hT hA hg hg₀ M
  have hM : normalizationToricDivisorCurvatureClass d = Submodule.Quotient.mk η :=
    chartHermitianLineMetric_curvatureClass_eq c A g hT hA hg hg₀ (normalizationToricDivisorReferenceMetric d) M
  rw [hM]
  change (Submodule.Quotient.mk η : AtlasDeRhamTwo c A) =
    Submodule.Quotient.mk (0 : closedChartTwoForms c A)
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x _ => ?_⟩
  have hZ : hermitianLineCurvature (fun _ : V => 1) x = 0 := by
    simpa only [zpow_zero, Int.cast_zero, zero_smul] using
      hermitianLineCurvature_zpow (m := fun _ : V => 1) (x := x) contDiffAt_const zero_lt_one 0
  change hermitianLineCurvature (fun _ : V => 1) x - 0 = extDeriv (0 : V → V [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hZ, sub_zero, chartForm_extDeriv_zero]

/-- Pullback curvature classes depend only on the integral toric divisor class. -/
theorem normalizationToricDivisorCurvatureClass_eq_of_coordinates (d d' : InvariantDivisor)
    (h : classCoordinates d' = classCoordinates d) :
    normalizationToricDivisorCurvatureClass d' = normalizationToricDivisorCurvatureClass d := by
  obtain ⟨m, rfl⟩ := (classCoordinates_eq_iff_principalDifference d d').mp h
  rw [normalizationToricDivisorCurvatureClass_add, normalizationToricDivisorCurvatureClass_principal, add_zero]

/-- The pullback curvature class is additive on the integral toric divisor lattice. -/
def normalizationToricDivisorCurvatureAddHom : InvariantDivisor →+ AtlasDeRhamTwo c A where
  toFun := normalizationToricDivisorCurvatureClass
  map_zero' := by
    have h : principalCharacterCoefficients (0 : Character) = 0 := by
      funext i
      simp [principalCharacterCoefficients]
    rw [← h]
    exact normalizationToricDivisorCurvatureClass_principal 0
  map_add' := normalizationToricDivisorCurvatureClass_add

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the basis (P,Q,H), the real curvature class of the canonical
cube is the pullback of (-3P+2H). -/
theorem normalizationCorrectionCanonicalCubeCurvatureClass_coordinates :
    normalizationCorrectionAnalyticCubeCurvatureClass =
      (-3 : ℤ) • normalizationToricDivisorCurvatureClass (liftCoordinates ⟨1, 0, 0⟩) +
        (2 : ℤ) • normalizationToricDivisorCurvatureClass (liftCoordinates ⟨0, 0, 1⟩) := by
  let p := liftCoordinates ⟨1, 0, 0⟩
  let h := liftCoordinates ⟨0, 0, 1⟩
  have hCoords : classCoordinates canonicalCubeBaseDivisor = classCoordinates ((-3 : ℤ) • p + (2 : ℤ) • h) := by
    rw [canonicalCubeBaseDivisor_coordinates]
    decide
  rw [← normalizationToricDivisorCurvatureClass_canonicalCube,
    normalizationToricDivisorCurvatureClass_eq_of_coordinates _ _ hCoords]
  change normalizationToricDivisorCurvatureAddHom ((-3 : ℤ) • p + (2 : ℤ) • h) =
    (-3 : ℤ) • normalizationToricDivisorCurvatureAddHom p + (2 : ℤ) • normalizationToricDivisorCurvatureAddHom h
  rw [map_add, map_zsmul, map_zsmul]

end

end Uniruledness.AbelianCover
