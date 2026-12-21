import Uniruledness.AbelianCover.KahlerCoordinateLeviCivita
import Uniruledness.AbelianCover.CoordinatePullbackScalarCurvature

/-!
# Independence of the real linear coordinates of a Hermitian metric
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ComplexOrder ContDiff Topology

noncomputable section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
private abbrev V := I → ℂ
private abbrev E := J → ℝ
private abbrev F := K → ℝ
private abbrev Mat := Matrix I I ℂ

private theorem hermitianPair_symm (A : Mat (I := I)) (hA : A.IsHermitian) (u v : V (I := I)) :
    hermitianRealPair A u v = hermitianRealPair A v u := by
  unfold hermitianRealPair
  rw [star_dotProduct,star_mulVec,← dotProduct_mulVec,hA.eq]
  rfl

private theorem hermitianPair_coordinate_sum (C : E (J := J) ≃L[ℝ] V (I := I)) (A : Mat (I := I))
    (u : V (I := I)) (a : E (J := J)) :
    (∑ j : J, hermitianRealPair A u (C (Pi.single j 1)) * a j) = hermitianRealPair A u (C a) := by
  let L : V (I := I) →ₗ[ℝ] ℝ := {
    toFun := hermitianRealPair A u
    map_add' v w := by unfold hermitianRealPair; rw [Matrix.mulVec_add,dotProduct_add,Complex.add_re]
    map_smul' b v := by
      change (star u ⬝ᵥ (A *ᵥ (b • v))).re = b * (star u ⬝ᵥ (A *ᵥ v)).re
      rw [Matrix.mulVec_smul,dotProduct_smul]
      exact Complex.reCLM.map_smul b _ }
  have hSum : ∑ j : J, a j • Pi.single j 1 = a := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  have h := congrArg (L.comp C.toLinearEquiv.toLinearMap) hSum
  simp only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe] at h
  change (∑ j : J, a j * hermitianRealPair A u (C (Pi.single j 1))) = hermitianRealPair A u (C a) at h
  simpa only [mul_comm] using h

/-- The real coordinate matrix is the original Hermitian real pairing
in the chosen linear coordinates. -/
theorem kahlerRealCoordinateMetric_pair (C : E (J := J) ≃L[ℝ] V (I := I)) (H : V (I := I) → Mat (I := I))
    (x u v : E (J := J)) (hH : (H (C x)).IsHermitian) :
    u ⬝ᵥ (kahlerRealCoordinateMetric C H x *ᵥ v) = hermitianRealPair (H (C x)) (C u) (C v) := by
  let A := H (C x)
  change (∑ i : J, u i * (∑ j : J, hermitianRealPair A (C (Pi.single i 1)) (C (Pi.single j 1)) * v j)) = _
  simp_rw [hermitianPair_coordinate_sum C A _ v]
  rw [hermitianPair_symm A hH (C u) (C v)]
  calc
    _ = ∑ i : J, hermitianRealPair A (C v) (C (Pi.single i 1)) * u i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hermitianPair_symm A hH (C (Pi.single i 1)) (C v),mul_comm]
    _ = _ := hermitianPair_coordinate_sum C A (C v) u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Changing the real linear basis pulls the Hermitian metric matrix
back to the matrix computed in the new coordinates. -/
theorem kahlerRealCoordinateMetric_linear_pullback
    (C : E (J := J) ≃L[ℝ] V (I := I)) (D : F (K := K) ≃L[ℝ] V (I := I))
    (H : V (I := I) → Mat (I := I)) (y : F (K := K)) (hH : (H (D y)).IsHermitian) :
    coordinateMetricPullback (kahlerRealCoordinateMetric C H) (D.trans C.symm) y =
      kahlerRealCoordinateMetric D H y := by
  let L := D.trans C.symm
  have hCL (w : F (K := K)) : C (L w) = D w := C.apply_symm_apply (D w)
  have hDerivative : fderiv ℝ (L : F (K := K) → E (J := J)) y = L.toContinuousLinearMap := L.hasFDerivAt.fderiv
  ext i j
  change coordinateMetricPullback (kahlerRealCoordinateMetric C H) L y i j = _
  rw [coordinateMetricPullback_apply,hDerivative]
  change L (Pi.single i 1) ⬝ᵥ (kahlerRealCoordinateMetric C H (L y) *ᵥ L (Pi.single j 1)) = _
  rw [kahlerRealCoordinateMetric_pair C H (L y) _ _ ((hCL y).symm ▸ hH),hCL,hCL,hCL]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the same complex point the scalar curvature of the underlying
real Hermitian metric is independent of its real linear coordinates. -/
theorem kahlerRealCoordinateScalar_invariant
    (C : E (J := J) ≃L[ℝ] V (I := I)) (D : F (K := K) ≃L[ℝ] V (I := I))
    (H : V (I := I) → Mat (I := I)) (z : V (I := I))
    (hH : ∀ i j, ContDiffAt ℝ 2 (fun x => H x i j) z)
    (hPos : ∀ᶠ x in 𝓝 z, (H x).PosDef) :
    let g := kahlerRealCoordinateMetric C H
    let k := kahlerRealCoordinateMetric D H
    coordinateScalarCurvature g (coordinateChristoffel g) (C.symm z) =
      coordinateScalarCurvature k (coordinateChristoffel k) (D.symm z) := by
  let g := kahlerRealCoordinateMetric C H
  let k := kahlerRealCoordinateMetric D H
  let L := D.trans C.symm
  let y := D.symm z
  have hL : L y = C.symm z := congrArg C.symm (D.apply_symm_apply z)
  have hC : C (C.symm z) = z := C.apply_symm_apply z
  have hMetric (i j : J) : ContDiffAt ℝ 2 (fun x => g x i j) (C.symm z) := by
    let u := C (Pi.single i 1)
    let v := C (Pi.single j 1)
    have hSmooth (a b : I) : ContDiffAt ℝ 2 (fun p => H (C p) a b) (C.symm z) := by
      have hEntry : ContDiffAt ℝ 2 (fun p => H p a b) (C (C.symm z)) := hC.symm ▸ hH a b
      have hCoord : ContDiffAt ℝ 2 (C : E (J := J) → V (I := I)) (C.symm z) := C.contDiff.contDiffAt
      have h := hEntry.comp (C.symm z) hCoord
      exact h
    change ContDiffAt ℝ 2 (fun p => hermitianRealPair (H (C p)) u v) (C.symm z)
    have hSum : ContDiffAt ℝ 2 (fun p : E (J := J) =>
        ∑ a : I, ∑ b : I, star u a * (H (C p) a b * v b)) (C.symm z) := by
      apply ContDiffAt.sum
      intro a _
      apply ContDiffAt.sum
      intro b _
      exact contDiffAt_const.mul ((hSmooth a b).mul contDiffAt_const)
    have hEq : (fun p : E (J := J) => hermitianRealPair (H (C p)) u v) =
        Complex.reCLM ∘ (fun p => ∑ a : I, ∑ b : I, star u a * (H (C p) a b * v b)) := by
      funext p
      simp only [hermitianRealPair,Matrix.mulVec,dotProduct,Finset.mul_sum,Function.comp_apply,Complex.reCLM_apply]
    rw [hEq]
    exact Complex.reCLM.contDiff.contDiffAt.comp (C.symm z) hSum
  have hDet : IsUnit (g (C.symm z)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (kahlerRealCoordinateMetric_posDef C H (C.symm z) (hC.symm ▸ hPos.self_of_nhds)).isUnit
  have hSymm : ∀ᶠ p in 𝓝 (C.symm z), ∀ i j, g p i j = g p j i := by
    filter_upwards [C.continuousAt.eventually (hC.symm ▸ hPos)] with p hp
    intro i j
    exact hermitianPair_symm _ hp.isHermitian _ _
  have hNear : coordinateMetricPullback g L =ᶠ[𝓝 y] k := by
    have hD : D y = z := D.apply_symm_apply z
    filter_upwards [D.continuousAt.eventually (hD.symm ▸ hPos)] with p hp
    exact kahlerRealCoordinateMetric_linear_pullback C D H p hp.isHermitian
  have hScalar := coordinateScalarCurvature_pullback g L y L L.hasFDerivAt L.contDiff.contDiffAt
    (hL.symm ▸ hMetric) (hL.symm ▸ hDet) (hL.symm ▸ hSymm)
  rw [coordinateScalarCurvature_metric_congr hNear,hL] at hScalar
  exact hScalar.symm

end

end Uniruledness.AbelianCover
