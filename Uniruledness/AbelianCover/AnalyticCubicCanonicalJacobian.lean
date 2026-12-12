import Mathlib.LinearAlgebra.Determinant
import Uniruledness.AbelianCover.AnalyticCubicDifferential
import Uniruledness.AbelianCover.NormalizationComplexAnalyticProjection

/-!
# The canonical cube Jacobian along the analytic branch charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Matrix Uniruledness.AppendixA
open scoped BigOperators Topology

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ

/-- In mixed cubic coordinates the ordinary complex Jacobian is the
product of the derivatives of the ramified coordinates. -/
theorem mixedCubicBaseCoordinates_fderiv_det (B : Finset I) (z : V) :
    (fderiv ℂ (mixedCubicBaseCoordinates B) z).toLinearMap.det = ∏ i ∈ B, (3 : ℂ) * z i ^ 2 := by
  let D := fderiv ℂ (mixedCubicBaseCoordinates B) z
  let b := Pi.basisFun ℂ I
  let a (i : I) := if i ∈ B then (3 : ℂ) * z i ^ 2 else 1
  have hM : LinearMap.toMatrix b b D.toLinearMap = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Matrix.diagonal_apply]
    change fderiv ℂ (mixedCubicBaseCoordinates B) z (b j) i = _
    rw [mixedCubicBaseCoordinates_fderiv_apply]
    by_cases hi : i ∈ B <;> simp [a, b, hi, Pi.basisFun_apply, Pi.single_apply]
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal]
  exact Fintype.prod_ite_mem B (fun i => (3 : ℂ) * z i ^ 2)

/-- Cubing the Jacobian gives the squared pullback of the branch
equations, multiplied by a nonzero constant, also at ramification points. -/
theorem mixedCubicBaseCoordinates_canonicalCubeJacobian (B : Finset I) (z : V) :
    ((fderiv ℂ (mixedCubicBaseCoordinates B) z).toLinearMap.det) ^ 3 =
      ((3 : ℂ) ^ 3) ^ B.card * ∏ i ∈ B, (mixedCubicBaseCoordinates B z i) ^ 2 := by
  rw [mixedCubicBaseCoordinates_fderiv_det, ← Finset.prod_pow]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [mixedCubicBaseCoordinates, if_pos hi, ← pow_mul, ← pow_mul]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each analytic branch chart of the explicit normalization has the
canonical cube Jacobian factor predicted by the squared branch divisors. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_canonicalCubeJacobian
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph (Fin 3 → ℂ) (Fin 3 → ℂ)) (z : Fin 3 → ℂ)
      (decode : (Fin 3 → ℂ) → (Fin 3 → ℂ) × (Fin 3 → ℂ)) (encode : (Fin 3 → ℂ) × (Fin 3 → ℂ) → (Fin 3 → ℂ)),
      decode z = p.val ∧ encode p.val = z ∧ AnalyticAt ℂ decode z ∧ AnalyticAt ℂ encode p.val ∧
      (∀ᶠ v in 𝓝 z, ∃ q : C.complexPolynomialSolutions, q.val = decode v ∧ encode q.val = v) ∧
      (∀ᶠ q in 𝓝 p, decode (encode q.val) = q.val) ∧
      ∀ᶠ v in 𝓝 z, ((fderiv ℂ (fun w => e (decode w).1) v).toLinearMap.det) ^ 3 =
        ((3 : ℂ) ^ 3) ^ B.card * ∏ j ∈ B, (e (decode v).1 j) ^ 2 := by
  obtain ⟨B, e, z, decode, encode, hDec, hEnc, hAD, hAE, hRight, hLeft, hBase⟩ :=
    C.complexPolynomialSolutions_has_analyticLocalMaps p
  refine ⟨B, e, z, decode, encode, hDec, hEnc, hAD, hAE, hRight, hLeft, ?_⟩
  have hNear : (fun v => e (decode v).1) =ᶠ[𝓝 z] mixedCubicBaseCoordinates B := hBase
  filter_upwards [hNear.fderiv (𝕜 := ℂ), hNear] with v hD hV
  rw [hD, hV]
  exact mixedCubicBaseCoordinates_canonicalCubeJacobian B v

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube Jacobian of the actual normalization projection
is the product of the squared branch equations in analytic coordinates,
up to the nonzero constant from the cubic powers. -/
theorem normalizationComplexProjection_has_canonicalCubeJacobianChart (q : normalizationComplexPoints) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph (Fin 3 → ℂ) (Fin 3 → ℂ))
      (C : NormalizationComplexAnalyticChart), q ∈ C.chart.source ∧
      let P (v : Fin 3 → ℂ) := toricComplexVertexChart C.baseIndex (normalizationComplexProjection (C.chart.symm v))
      let F := e ∘ P
      ∀ᶠ v in 𝓝 (C.chart q), F v = mixedCubicBaseCoordinates B v ∧
        ((fderiv ℂ F v).toLinearMap.det) ^ 3 = ((3 : ℂ) ^ 3) ^ B.card * ∏ j ∈ B,
          (MvPolynomial.aeval (P v) (hBranchPolynomialSection ℂ C.baseIndex (C.radicalOrder j.castSucc))) ^ 2 := by
  obtain ⟨B, e, C, hC, hBranch, hProj⟩ := normalizationComplexPoint_has_analyticChart_with_baseProjection q
  let P (v : Fin 3 → ℂ) := toricComplexVertexChart C.baseIndex (normalizationComplexProjection (C.chart.symm v))
  let F := e ∘ P
  have hBase : C.baseChart = toricComplexVertexMap C.baseIndex := by
    funext v
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
    exact Subtype.ext ((C.baseChart_schemePoint v).symm.trans (toricComplexVertexMap_schemePoint C.baseIndex v))
  have hNear : F =ᶠ[𝓝 (C.chart q)] mixedCubicBaseCoordinates B := by
    filter_upwards [C.chart.open_target.eventually_mem (C.chart.map_source hC), hProj] with v hv hV
    change e (toricComplexVertexChart C.baseIndex (normalizationComplexProjection (C.chart.symm v))) = _
    rw [C.base_coordinate v hv, hBase, toricComplexVertexChart_apply_vertexMap]
    exact hV
  refine ⟨B, e, C, hC, ?_⟩
  filter_upwards [hNear.fderiv (𝕜 := ℂ), hNear] with v hD hv
  refine ⟨hv, ?_⟩
  change ((fderiv ℂ F v).toLinearMap.det) ^ 3 = _
  rw [hD, mixedCubicBaseCoordinates_canonicalCubeJacobian, ← hv]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact congrArg (· ^ (2 : ℕ)) (hBranch j hj (P v))

end

end Uniruledness.AbelianCover
