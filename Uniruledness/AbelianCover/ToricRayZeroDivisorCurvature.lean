import Uniruledness.AbelianCover.CanonicalCubeRationalFrames
import Uniruledness.AbelianCover.CanonicalCubeReferenceMetric
import Uniruledness.AbelianCover.HermitianLineCurvatureClassFrame
import Uniruledness.AbelianCover.HermitianLineCurvatureClassTensor
import Uniruledness.AbelianCover.NormalizationExceptionalComplexBoundary
import Uniruledness.AbelianCover.ToricComplexCartierCocycle
import Uniruledness.AbelianCover.ToricVertexChartRaySections

/-!
# Toric divisor curvature restricted to the exceptional boundary
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped ContDiff LinearAlgebra.Projectivization Manifold

noncomputable section

private abbrev X := Fin 2 → ℂ
private abbrev B := toricRayZeroComplexPoints

local instance (I : Type) [Fintype I] : T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I
local instance : CompactSpace B := toricRayZeroComplexPoints_compactSpace
local instance : ChartedSpace X B := toricRayZeroComplexChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ω B := toricRayZeroComplexPoints_isRealManifold
local instance : IsManifold (𝓘(ℝ, X)) ∞ B := IsManifold.of_le (n := ω) le_top

private abbrev c (i : B) := chartAt X i
private abbrev A (i j : B) (x : X) := fderiv ℂ ((c i).symm.trans (c j)) x
private abbrev b (i : B) := (toricRayZeroChartIndexAt i).val.1
private abbrev P := toricRayZeroChartAffineCoordinates

/-- The restriction of a toric Cartier transition to the complex boundary. -/
def toricRayZeroDivisorTransition (d : InvariantDivisor) (i j : B) (x : X) : ℂ :=
  toricComplexDivisorFrameChange d (b i) (b j) (P i x)

private theorem boundaryVertexProjection (i q : B) (hq : q ∈ (c i).source) :
    toricComplexVertexMap (b i) (P i (c i q)) = q.val := by
  rw [toricRayZeroChartAffineCoordinates_vertexMap, (c i).left_inv hq]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restricted Cartier transition is a holomorphic unit on each overlap. -/
theorem toricRayZeroDivisorTransition_analyticAt_ne_zero (d : InvariantDivisor) (i j : B)
    (x : X) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ (toricRayZeroDivisorTransition d i j) x ∧ toricRayZeroDivisorTransition d i j x ≠ 0 := by
  let q := (c i).symm x
  have hi : q ∈ (c i).source := (c i).map_target hx.1
  have hx' : c i q = x := (c i).right_inv hx.1
  have hBase : toricComplexVertexMap (b i) (P i x) = toricComplexVertexMap (b j) (P j (c j q)) := by
    rw [← hx', boundaryVertexProjection i q hi, boundaryVertexProjection j q hx.2]
  obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation (b i) (b j) (P i x) (P j (c j q)) hBase
  obtain ⟨hA, hVal⟩ := toricComplexDivisorFrameChange_eq_evaluation d (b i) (b j) (P i x) e he
  let L := (rayZeroNormalProductEquiv (toricRayZeroChartIndexAt i).val.2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ X ℂ)
  have hP : AnalyticAt ℂ (P i) x := L.analyticAt x
  refine ⟨hA.comp hP, ?_⟩
  change toricComplexDivisorFrameChange d (b i) (b j) (P i x) ≠ 0
  rw [hVal]
  exact inv_ne_zero (((divisorUnitCocycle ℂ d).unit (b i) (b j)).isUnit.map e).ne_zero

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toricRayZeroDivisorTransition_cocycle (d : InvariantDivisor) (i j k q : B)
    (hi : q ∈ (c i).source) (hj : q ∈ (c j).source) (hk : q ∈ (c k).source) :
    toricRayZeroDivisorTransition d i k (c i q) =
      toricRayZeroDivisorTransition d j k (c j q) * toricRayZeroDivisorTransition d i j (c i q) :=
  toricComplexDivisorFrameChange_cocycle d (b i) (b j) (b k)
    (P i (c i q)) (P j (c j q)) (P k (c k q))
    ((boundaryVertexProjection i q hi).trans (boundaryVertexProjection j q hj).symm)
    ((boundaryVertexProjection i q hi).trans (boundaryVertexProjection k q hk).symm)

/-- A smooth positive Hermitian metric on the restriction of a toric divisor line. -/
def toricRayZeroDivisorReferenceMetric (d : InvariantDivisor) :
    ChartHermitianLineMetric c (toricRayZeroDivisorTransition d) := by
  let h := exists_smoothHolomorphicLineReferenceDensity (toricRayZeroDivisorTransition d)
    (fun i j x hx => (toricRayZeroDivisorTransition_analyticAt_ne_zero d i j x hx).1)
    (fun i j x hx => (toricRayZeroDivisorTransition_analyticAt_ne_zero d i j x hx).2)
    (toricRayZeroDivisorTransition_cocycle d)
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

/-- The real curvature class on the boundary of the restricted divisor line. -/
def toricRayZeroDivisorCurvatureClass (d : InvariantDivisor) : AtlasDeRhamTwo c A :=
  Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A (toricRayZeroDivisorTransition d)
    toricRayZeroChartAt_transition_analyticAt
    (fun i j x hx => (toricRayZeroChartAt_transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (toricRayZeroDivisorTransition_analyticAt_ne_zero d i j x hx).1)
    (fun i j x hx => (toricRayZeroDivisorTransition_analyticAt_ne_zero d i j x hx).2)
    (toricRayZeroDivisorReferenceMetric d))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toricRayZeroDivisorCurvatureClass_eq_zero_of_transition_one
    (d : InvariantDivisor)
    (hG : ∀ i j q : B, q ∈ (c i).source → q ∈ (c j).source → toricRayZeroDivisorTransition d i j (c i q) = 1) :
    toricRayZeroDivisorCurvatureClass d = 0 := by
  let g := toricRayZeroDivisorTransition d
  let m : ChartHermitianLineMetric c g :=
    ⟨fun _ _ => 1, fun _ => contDiffOn_const, fun _ _ _ => zero_lt_one,
      fun i j q hi hj => by
        change (1 : ℝ) = 1 * Complex.normSq (toricRayZeroDivisorTransition d i j (c i q))
        rw [hG i j q hi hj]
        norm_num⟩
  let hT := toricRayZeroChartAt_transition_analyticAt
  let hD i j x hx := (hT i j x hx).differentiableAt.hasFDerivAt
  let hA i j x hx := (toricRayZeroDivisorTransition_analyticAt_ne_zero d i j x hx).1
  let hN i j x hx := (toricRayZeroDivisorTransition_analyticAt_ne_zero d i j x hx).2
  let η := chartHermitianLineMetricCurvature c A g hT hD hA hN m
  have hM : toricRayZeroDivisorCurvatureClass d = Submodule.Quotient.mk η :=
    chartHermitianLineMetric_curvatureClass_eq c A g hT hD hA hN (toricRayZeroDivisorReferenceMetric d) m
  rw [hM]
  change (Submodule.Quotient.mk η : AtlasDeRhamTwo c A) =
    Submodule.Quotient.mk (0 : closedChartTwoForms c A)
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x _ => ?_⟩
  have hZero : hermitianLineCurvature (fun _ : X => 1) x = 0 := by
    simpa only [zpow_zero, Int.cast_zero, zero_smul] using
      hermitianLineCurvature_zpow (m := fun _ : X => 1) (x := x) contDiffAt_const zero_lt_one 0
  change hermitianLineCurvature (fun _ : X => 1) x - 0 = extDeriv (0 : X → X [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hZero, sub_zero, chartForm_extDeriv_zero]

/-- The restriction of a principal toric divisor has zero real curvature class. -/
theorem toricRayZeroDivisorCurvatureClass_principal (m : Character) :
    toricRayZeroDivisorCurvatureClass (principalCharacterCoefficients m) = 0 := by
  apply toricRayZeroDivisorCurvatureClass_eq_zero_of_transition_one
  intro i j q hi hj
  exact toricComplexDivisorFrameChange_principal m (b i) (b j) (P i (c i q)) (P j (c j q))
    ((boundaryVertexProjection i q hi).trans (boundaryVertexProjection j q hj).symm)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The branch line is trivial on the boundary, as witnessed by a
branch section whose coefficient is one in every boundary chart. -/
theorem toricRayZeroDivisorCurvatureClass_branch :
    toricRayZeroDivisorCurvatureClass (boundaryDivisor 5) = 0 := by
  apply toricRayZeroDivisorCurvatureClass_eq_zero_of_transition_one
  intro i j q hi hj
  let z := P i (c i q)
  let w := P j (c j q)
  let k := (toricRayZeroChartIndexAt i).val.2
  let l := (toricRayZeroChartIndexAt j).val.2
  have hZ : z k = 0 := rayZeroNormalProductEquiv_symm_apply_normal k (c i q, 0)
  have hW : w l = 0 := rayZeroNormalProductEquiv_symm_apply_normal l (c j q, 0)
  have hX (a : B) (v : Fin 3 → ℂ) (hv : v (toricRayZeroChartIndexAt a).val.2 = 0) :
      MvPolynomial.aeval v (hBranchPolynomialSection ℂ (b a) 0) = 1 := by
    let ev : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval v).toRingHom
    have hEval : ev (MvPolynomial.X (toricRayZeroChartIndexAt a).val.2) = 0 := by
      change MvPolynomial.aeval v (MvPolynomial.X (toricRayZeroChartIndexAt a).val.2) = 0
      rwa [MvPolynomial.aeval_X]
    exact hBranchSection_map_eq_one_on_rayZero 0 (b a) _ (toricRayZeroChartIndexAt a).property ev hEval
  have hBase : toricComplexVertexMap (b i) z = toricComplexVertexMap (b j) w :=
    (boundaryVertexProjection i q hi).trans (boundaryVertexProjection j q hj).symm
  have hFrame := (toricComplexBranchFrameChange_spec (b i) (b j) z w hBase).2.2 0
  rw [hX i z hZ, hX j w hW, mul_one] at hFrame
  change (toricComplexBranchFrameChange (b i) (b j) z)⁻¹ = 1
  rw [← hFrame, inv_one]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Addition of toric divisors adds their restricted real curvature classes. -/
theorem toricRayZeroDivisorCurvatureClass_add (d d' : InvariantDivisor) :
    toricRayZeroDivisorCurvatureClass (d + d') =
      toricRayZeroDivisorCurvatureClass d + toricRayZeroDivisorCurvatureClass d' := by
  let hT := toricRayZeroChartAt_transition_analyticAt
  let hD i j x hx := (hT i j x hx).differentiableAt.hasFDerivAt
  let h := toricRayZeroDivisorTransition_analyticAt_ne_zero
  let m := toricRayZeroDivisorReferenceMetric
  let g := toricRayZeroDivisorTransition
  let G (i j : B) (x : X) := g d i j x * g d' i j x
  have hTensor := chartHermitianLineMetric_curvatureClass_tensor c A hT hD
    (fun i j x hx => (h d i j x hx).1) (fun i j x hx => (h d i j x hx).2)
    (fun i j x hx => (h d' i j x hx).1) (fun i j x hx => (h d' i j x hx).2)
    (m d) (m d')
  have hFrame (i j q : B) (hi : q ∈ (c i).source) (hj : q ∈ (c j).source) :
      G i j (c i q) * (1 : ℂ) = 1 * g (d + d') i j (c i q) := by
    rw [mul_one, one_mul]
    exact (toricComplexDivisorFrameChange_add d d' (b i) (b j) (P i (c i q)) (P j (c j q))
      ((boundaryVertexProjection i q hi).trans (boundaryVertexProjection j q hj).symm)).symm
  refine Eq.trans ?_ hTensor
  exact chartHermitianLineMetric_curvatureClass_eq_of_changeFrame (f := fun _ _ => 1) A hT hD
    (fun i j x hx => ((h d i j x hx).1).mul ((h d' i j x hx).1))
    (fun i j x hx => mul_ne_zero (h d i j x hx).2 (h d' i j x hx).2)
    (fun i j x hx => (h (d + d') i j x hx).1) (fun i j x hx => (h (d + d') i j x hx).2)
    (fun _ _ _ => analyticAt_const) (fun _ _ _ => one_ne_zero) hFrame ((m d).tensor (m d')) (m (d + d'))

/-- The boundary curvature class depends only on the toric divisor class. -/
theorem toricRayZeroDivisorCurvatureClass_eq_of_coordinates (d d' : InvariantDivisor)
    (h : classCoordinates d' = classCoordinates d) :
    toricRayZeroDivisorCurvatureClass d' = toricRayZeroDivisorCurvatureClass d := by
  obtain ⟨m, rfl⟩ := (classCoordinates_eq_iff_principalDifference d d').mp h
  rw [toricRayZeroDivisorCurvatureClass_add, toricRayZeroDivisorCurvatureClass_principal, add_zero]

/-- Restricted curvature is an additive map of the integral toric divisor lattice. -/
def toricRayZeroDivisorCurvatureAddHom : InvariantDivisor →+ AtlasDeRhamTwo c A where
  toFun := toricRayZeroDivisorCurvatureClass
  map_zero' := by
    have h : principalCharacterCoefficients (0 : Character) = 0 := by
      funext i
      simp [principalCharacterCoefficients]
    rw [← h]
    exact toricRayZeroDivisorCurvatureClass_principal 0
  map_add' := toricRayZeroDivisorCurvatureClass_add

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the canonical cube to the exceptional boundary
has real curvature class (-3P), since the H line is trivial there. -/
theorem toricRayZeroDivisorCurvatureClass_canonicalCube :
    toricRayZeroDivisorCurvatureClass canonicalCubeBaseDivisor =
      (-3 : ℤ) • toricRayZeroDivisorCurvatureClass (liftCoordinates ⟨1, 0, 0⟩) := by
  let P₀ := liftCoordinates ⟨1, 0, 0⟩
  let H₀ := boundaryDivisor 5
  have hCoords : classCoordinates canonicalCubeBaseDivisor = classCoordinates ((-3 : ℤ) • P₀ + (2 : ℤ) • H₀) := by
    rw [canonicalCubeBaseDivisor_coordinates]
    decide
  rw [toricRayZeroDivisorCurvatureClass_eq_of_coordinates _ _ hCoords]
  change toricRayZeroDivisorCurvatureAddHom ((-3 : ℤ) • P₀ + (2 : ℤ) • H₀) =
    (-3 : ℤ) • toricRayZeroDivisorCurvatureAddHom P₀
  rw [map_add, map_zsmul, map_zsmul]
  change (-3 : ℤ) • toricRayZeroDivisorCurvatureClass P₀ + (2 : ℤ) • toricRayZeroDivisorCurvatureClass H₀ =
    (-3 : ℤ) • toricRayZeroDivisorCurvatureClass P₀
  rw [toricRayZeroDivisorCurvatureClass_branch, smul_zero, add_zero]

private theorem rayOne_absent_of_rayZero_chart (i : MaximalChart) (k : Fin 3) :
    chartFacet i k = 0 → (1 : Fin 6) ∉ chartFacets i := by decide +revert

/-- The first ray is absent from every vertex chart of the ray-zero boundary. -/
theorem toricRayZeroDivisorTransition_rayOne (i j q : B) (hi : q ∈ (c i).source) (hj : q ∈ (c j).source) :
    toricRayZeroDivisorTransition (boundaryDivisor 1) i j (c i q) = 1 := by
  have hI := rayOne_absent_of_rayZero_chart (b i) (toricRayZeroChartIndexAt i).val.2
    (toricRayZeroChartIndexAt i).property
  have hJ := rayOne_absent_of_rayZero_chart (b j) (toricRayZeroChartIndexAt j).val.2
    (toricRayZeroChartIndexAt j).property
  have hE := toricComplexRayEquation_frameChange 1 (b i) (b j) (P i (c i q)) (P j (c j q))
    ((boundaryVertexProjection i q hi).trans (boundaryVertexProjection j q hj).symm)
  rw [vertexChart_rayEquation_eq_one _ _ hI, vertexChart_rayEquation_eq_one _ _ hJ,
    map_one, map_one, mul_one] at hE
  exact hE.symm

/-- The first ray has trivial real curvature on the boundary of ray zero. -/
theorem toricRayZeroDivisorCurvatureClass_rayOne :
    toricRayZeroDivisorCurvatureClass (boundaryDivisor 1) = 0 :=
  toricRayZeroDivisorCurvatureClass_eq_zero_of_transition_one _ toricRayZeroDivisorTransition_rayOne

/-- The class Q restricts trivially on the exceptional boundary. -/
theorem toricRayZeroDivisorCurvatureClass_basisQ :
    toricRayZeroDivisorCurvatureClass (liftCoordinates ⟨0, 1, 0⟩) = 0 := by
  have h : classCoordinates (liftCoordinates ⟨0, 1, 0⟩) =
      classCoordinates (boundaryDivisor 1 + boundaryDivisor 5) := by decide
  rw [toricRayZeroDivisorCurvatureClass_eq_of_coordinates _ _ h,
    toricRayZeroDivisorCurvatureClass_add, toricRayZeroDivisorCurvatureClass_rayOne,
    toricRayZeroDivisorCurvatureClass_branch, add_zero]

/-- The toric normal line has class (-2P) on the exceptional boundary. -/
theorem toricRayZeroDivisorCurvatureClass_normal :
    toricRayZeroDivisorCurvatureClass (boundaryDivisor 0) =
      (-2 : ℤ) • toricRayZeroDivisorCurvatureClass (liftCoordinates ⟨1, 0, 0⟩) := by
  let P₀ := liftCoordinates ⟨1, 0, 0⟩
  let Q₀ := liftCoordinates ⟨0, 1, 0⟩
  have h : classCoordinates (boundaryDivisor 0) = classCoordinates ((-2 : ℤ) • P₀ + Q₀) := by decide
  rw [toricRayZeroDivisorCurvatureClass_eq_of_coordinates _ _ h]
  change toricRayZeroDivisorCurvatureAddHom ((-2 : ℤ) • P₀ + Q₀) =
    (-2 : ℤ) • toricRayZeroDivisorCurvatureAddHom P₀
  rw [map_add, map_zsmul]
  change (-2 : ℤ) • toricRayZeroDivisorCurvatureClass P₀ + toricRayZeroDivisorCurvatureClass Q₀ = _
  rw [toricRayZeroDivisorCurvatureClass_basisQ, add_zero]
  rfl

end

end Uniruledness.AbelianCover
