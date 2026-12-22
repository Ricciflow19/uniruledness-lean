import Uniruledness.AbelianCover.CoordinateScalarOrthonormalTrace
import Uniruledness.AbelianCover.CoordinateModelCurvatureEndomorphism
import Uniruledness.AbelianCover.KahlerRealCoordinateMetricInvariance
import Uniruledness.AbelianCover.KahlerCoordinateCurvature
import Uniruledness.AbelianCover.KahlerMetricCoordinateRicci

/-!
# The Kähler scalar trace in the coordinate Levi–Civita convention
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Manifold Matrix.Norms.Elementwise Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
private abbrev V := I → ℂ
private abbrev E := J → ℝ
private abbrev Mat := Matrix I I ℂ

/-- Real coordinates determined by an algebraic basis of the complex
coordinate space considered as a real vector space. -/
def kahlerBasisCoordinateEquiv (B : Module.Basis J ℝ (V (I := I))) : E (J := J) ≃L[ℝ] V (I := I) :=
  B.equivFun.symm.toContinuousLinearEquiv

private theorem kahlerBasisCoordinateEquiv_single (B : Module.Basis J ℝ (V (I := I))) (i : J) :
    kahlerBasisCoordinateEquiv B (Pi.single i 1) = B i := by
  change B.equivFun.symm (Pi.single i 1) = B i
  apply B.equivFun.injective
  simp [Module.Basis.equivFun_apply]

private theorem hermitianRealPair_symm' (H : Mat (I := I)) (hH : H.IsHermitian) (u v : V (I := I)) :
    hermitianRealPair H u v = hermitianRealPair H v u := by
  unfold hermitianRealPair
  rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hH.eq]
  rfl

private theorem hermitianRealPair_in_basis (H : Mat (I := I)) (hHerm : H.IsHermitian)
    (B : Module.Basis J ℝ (V (I := I))) (hB : ∀ i j, hermitianRealPair H (B i) (B j) = (1 : Matrix J J ℝ) i j)
    (w : E (J := J)) (j : J) : hermitianRealPair H (kahlerBasisCoordinateEquiv B w) (B j) = w j := by
  let C := kahlerBasisCoordinateEquiv B
  let L : V (I := I) →ₗ[ℝ] ℝ := {
    toFun := hermitianRealPair H (B j)
    map_add' a b := by unfold hermitianRealPair; rw [Matrix.mulVec_add,dotProduct_add,Complex.add_re]
    map_smul' a b := by
      change (star (B j) ⬝ᵥ (H *ᵥ (a • b))).re = a * (star (B j) ⬝ᵥ (H *ᵥ b)).re
      rw [Matrix.mulVec_smul, dotProduct_smul]
      exact Complex.reCLM.map_smul a _ }
  have hSum : ∑ i : J, w i • Pi.single i 1 = w := by
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  change hermitianRealPair H (C w) (B j) = w j
  rw [hermitianRealPair_symm' H hHerm]
  change L (C w) = w j
  conv_lhs => rw [← hSum]
  rw [map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  have hTerm (i : J) : L (C (Pi.single i 1)) = (1 : Matrix J J ℝ) j i := by
    change hermitianRealPair H (B j) (kahlerBasisCoordinateEquiv B (Pi.single i 1)) = _
    rw [kahlerBasisCoordinateEquiv_single, hB]
  simp [hTerm, Matrix.one_apply, mul_ite]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In real coordinates adapted to a Hermitian orthonormal frame, the
coordinate scalar curvature is the double trace of the curvature of
the Hermitian matrix connection. -/
theorem kahlerCoordinateScalar_eq_adaptedRicciTrace
    (H : V (I := I) → Mat (I := I)) (form : V (I := I) → V (I := I) [⋀^Fin 2]→L[ℝ] ℝ) (z : V (I := I))
    (hH : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 H x)
    (hPos : ∀ᶠ x in 𝓝 z, (H x).PosDef)
    (hClosed : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ form x ∧ extDeriv form x = 0)
    (hForm : ∀ᶠ x in 𝓝 z, ∀ i j : I, ∀ a b : ℂ,
      form x ![Pi.single i a,Pi.single j b] = (star a * H x i j * b).im)
    (B : Module.Basis J ℝ (V (I := I)))
    (hB : ∀ i j, hermitianRealPair (H z) (B i) (B j) = (1 : Matrix J J ℝ) i j) :
    let C := kahlerBasisCoordinateEquiv B
    let y := C.symm z
    let g := kahlerRealCoordinateMetric C H
    let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z
    coordinateScalarCurvature g (coordinateChristoffel g) y =
      ∑ i : J, ∑ j : J, hermitianRealPair (H z) (R (B j) (B i) *ᵥ B i) (B j) := by
  let C := kahlerBasisCoordinateEquiv B
  let y := C.symm z
  let g := kahlerRealCoordinateMetric C H
  let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z
  have hz : C y = z := C.apply_symm_apply z
  have hC (i : J) : C (Pi.single i 1) = B i := kahlerBasisCoordinateEquiv_single B i
  have hIdentity : g y = 1 := by
    ext i j
    change hermitianRealPair (H (C y)) (C (Pi.single i 1)) (C (Pi.single j 1)) = (1 : Matrix J J ℝ) i j
    simp only [hz,hC,hB]
  have hEntries : ∀ᶠ x in 𝓝 z, ∀ i j, ContDiffAt ℝ 2 (fun p => H p i j) x :=
    hH.mono (fun _ hx i j => matrixEntry_contDiffAt i j hx)
  have hMetric (i j : J) : ContDiffAt ℝ 2 (fun p => g p i j) y := by
    let u := C (Pi.single i 1)
    let v := C (Pi.single j 1)
    have hSmooth (a b : I) : ContDiffAt ℝ 2 (fun p => H (C p) a b) y := by
      have hEntry : ContDiffAt ℝ 2 (fun p => H p a b) (C y) := hz.symm ▸ hEntries.self_of_nhds a b
      have hC : ContDiffAt ℝ 2 (C : E (J := J) → V (I := I)) y := C.contDiff.contDiffAt
      have h := hEntry.comp y hC
      exact h
    change ContDiffAt ℝ 2 (fun p => hermitianRealPair (H (C p)) u v) y
    have hSum : ContDiffAt ℝ 2 (fun p : E (J := J) =>
        ∑ a : I, ∑ b : I, star u a * (H (C p) a b * v b)) y := by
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
    exact Complex.reCLM.contDiff.contDiffAt.comp y hSum
  have hΓ : ∀ i j k, ContDiffAt ℝ 1 (fun p => coordinateChristoffel g p i j k) y :=
    coordinateChristoffel_contDiffAt hMetric (by rw [hIdentity]; simp)
  have hSymm : ∀ᶠ p in 𝓝 y, ∀ i j, g p i j = g p j i := by
    filter_upwards [C.continuousAt.eventually (hz.symm ▸ hPos)] with p hp
    intro i j
    exact hermitianRealPair_symm' _ hp.isHermitian _ _
  have hEnd : ∀ i j k, ContDiffAt ℝ 1 (fun p => coordinateChristoffel g p i j k) y := hΓ
  have hA (w : V (I := I)) : DifferentiableAt ℝ (fun x => kahlerCoordinateMatrixConnection H x w) (C y) := by
    rw [hz]
    exact kahlerCoordinateMatrixConnection_differentiableAt H z w hH
      (hPos.mono (fun _ hp => (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit))
  have hCurv (i j : J) : C (coordinateCurvatureEndomorphism g y (Pi.single j 1) (Pi.single i 1) *ᵥ Pi.single i 1) =
      R (B j) (B i) *ᵥ B i := by
    rw [← coordinateCurvatureEndomorphism_eq_modelCovariantCurvature g y _ _ _ hEnd]
    have h := kahlerRealChristoffel_curvature_eq C H form y (Pi.single j 1) (Pi.single i 1) (Pi.single i 1)
      ((hz.symm ▸ hEntries).mono (fun _ hp i j => (hp i j).differentiableAt (by norm_num)))
      (hz.symm ▸ hPos) (hz.symm ▸ hClosed) (hz.symm ▸ hForm) hA
    simp only [hz,hC] at h
    exact h
  change coordinateScalarCurvature g (coordinateChristoffel g) y = _
  rw [coordinateScalarCurvature_eq_double_trace_at_identity_metric g y hIdentity hΓ hSymm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hCurv i j]
  exact (hermitianRealPair_in_basis (H z) hPos.self_of_nhds.isHermitian B hB _ j).symm

private theorem hermitianRealPair_eq_inner (H : Mat (I := I)) (hH : H.PosDef) (u v : V (I := I)) :
    letI : NormedAddCommGroup (V (I := I)) := H.toNormedAddCommGroup hH
    letI : SeminormedAddCommGroup (V (I := I)) := H.toSeminormedAddCommGroup hH.posSemidef
    letI : InnerProductSpace ℂ (V (I := I)) := H.toInnerProductSpace hH.posSemidef
    letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
    hermitianRealPair H u v = ⟪u,v⟫_ℝ := by
  change (star u ⬝ᵥ (H *ᵥ v)).re = ((H *ᵥ v) ⬝ᵥ star u).re
  rw [dotProduct_comm]

set_option maxHeartbeats 1000000 in
private theorem frame_pair_is_unit (H : Mat (I := I)) (hH : H.PosDef) :
    letI : NormedAddCommGroup (V (I := I)) := H.toNormedAddCommGroup hH
    letI : SeminormedAddCommGroup (V (I := I)) := H.toSeminormedAddCommGroup hH.posSemidef
    letI : InnerProductSpace ℂ (V (I := I)) := H.toInnerProductSpace hH.posSemidef
    letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
    ∀ b : OrthonormalBasis I ℂ (V (I := I)), ∀ i j : I × Fin 2,
      hermitianRealPair H ((kahlerRealOrthonormalFrame b).toBasis i) ((kahlerRealOrthonormalFrame b).toBasis j) =
        (1 : Matrix (I × Fin 2) (I × Fin 2) ℝ) i j := by
  letI : NormedAddCommGroup (V (I := I)) := H.toNormedAddCommGroup hH
  letI : SeminormedAddCommGroup (V (I := I)) := H.toSeminormedAddCommGroup hH.posSemidef
  letI : InnerProductSpace ℂ (V (I := I)) := H.toInnerProductSpace hH.posSemidef
  letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
  intro b i j
  rw [hermitianRealPair_eq_inner H hH]
  change ⟪kahlerRealOrthonormalFrame b i,kahlerRealOrthonormalFrame b j⟫_ℝ = _
  rw [orthonormal_iff_ite.mp (kahlerRealOrthonormalFrame b).orthonormal, Matrix.one_apply]

set_option maxHeartbeats 1000000 in
private theorem frame_double_trace_eq (H : Mat (I := I)) (hH : H.PosDef) (R : V (I := I) → V (I := I) → Mat (I := I)) :
    letI : NormedAddCommGroup (V (I := I)) := H.toNormedAddCommGroup hH
    letI : SeminormedAddCommGroup (V (I := I)) := H.toSeminormedAddCommGroup hH.posSemidef
    letI : InnerProductSpace ℂ (V (I := I)) := H.toInnerProductSpace hH.posSemidef
    letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
    ∀ b : OrthonormalBasis I ℂ (V (I := I)),
      let B := (kahlerRealOrthonormalFrame b).toBasis
      (∑ i : I × Fin 2, ∑ j : I × Fin 2, hermitianRealPair H (R (B j) (B i) *ᵥ B i) (B j)) =
      ∑ i : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
        (kahlerRealOrthonormalFrame b i) (kahlerRealOrthonormalFrame b i) := by
  letI : NormedAddCommGroup (V (I := I)) := H.toNormedAddCommGroup hH
  letI : SeminormedAddCommGroup (V (I := I)) := H.toSeminormedAddCommGroup hH.posSemidef
  letI : InnerProductSpace ℂ (V (I := I)) := H.toInnerProductSpace hH.posSemidef
  letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
  intro b
  dsimp only [kahlerRealRicciContraction, kahlerCovariantCurvature]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hermitianRealPair_eq_inner H hH]
  rfl
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem adapted_frame_scalar_of_basis
    (H : V (I := I) → Mat (I := I)) (z : V (I := I)) (hP : (H z).PosDef)
    (R : V (I := I) → V (I := I) → Mat (I := I))
    (hAll : ∀ (B : Module.Basis (I × Fin 2) ℝ (V (I := I))),
      (∀ i j, hermitianRealPair (H z) (B i) (B j) = (1 : Matrix (I × Fin 2) (I × Fin 2) ℝ) i j) →
      let C := kahlerBasisCoordinateEquiv B
      let g := kahlerRealCoordinateMetric C H
      coordinateScalarCurvature g (coordinateChristoffel g) (C.symm z) =
        ∑ i : I × Fin 2, ∑ j : I × Fin 2, hermitianRealPair (H z) (R (B j) (B i) *ᵥ B i) (B j)) :
    letI : NormedAddCommGroup (V (I := I)) := (H z).toNormedAddCommGroup hP
    letI : SeminormedAddCommGroup (V (I := I)) := (H z).toSeminormedAddCommGroup hP.posSemidef
    letI : InnerProductSpace ℂ (V (I := I)) := (H z).toInnerProductSpace hP.posSemidef
    letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
    ∀ b : OrthonormalBasis I ℂ (V (I := I)),
      let C := kahlerBasisCoordinateEquiv (kahlerRealOrthonormalFrame b).toBasis
      let g := kahlerRealCoordinateMetric C H
      coordinateScalarCurvature g (coordinateChristoffel g) (C.symm z) =
        ∑ i : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
          (kahlerRealOrthonormalFrame b i) (kahlerRealOrthonormalFrame b i) := by
  letI : NormedAddCommGroup (V (I := I)) := (H z).toNormedAddCommGroup hP
  letI : SeminormedAddCommGroup (V (I := I)) := (H z).toSeminormedAddCommGroup hP.posSemidef
  letI : InnerProductSpace ℂ (V (I := I)) := (H z).toInnerProductSpace hP.posSemidef
  letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
  intro b
  let B := (kahlerRealOrthonormalFrame b).toBasis
  exact (hAll B (frame_pair_is_unit (H z) hP b)).trans (frame_double_trace_eq (H z) hP R b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem arbitrary_frame_scalar_of_basis
    (C : E (J := J) ≃L[ℝ] V (I := I)) (H : V (I := I) → Mat (I := I))
    (z : V (I := I)) (hP : (H z).PosDef) (R : V (I := I) → V (I := I) → Mat (I := I))
    (hAll : ∀ (B : Module.Basis (I × Fin 2) ℝ (V (I := I))),
      (∀ i j, hermitianRealPair (H z) (B i) (B j) = (1 : Matrix (I × Fin 2) (I × Fin 2) ℝ) i j) →
      let D := kahlerBasisCoordinateEquiv B
      let g := kahlerRealCoordinateMetric D H
      coordinateScalarCurvature g (coordinateChristoffel g) (D.symm z) =
        ∑ i : I × Fin 2, ∑ j : I × Fin 2, hermitianRealPair (H z) (R (B j) (B i) *ᵥ B i) (B j))
    (hInv : ∀ (B : Module.Basis (I × Fin 2) ℝ (V (I := I))),
        let D := kahlerBasisCoordinateEquiv B
        let g := kahlerRealCoordinateMetric C H
        let g' := kahlerRealCoordinateMetric D H
        coordinateScalarCurvature g (coordinateChristoffel g) (C.symm z) =
          coordinateScalarCurvature g' (coordinateChristoffel g') (D.symm z)) :
    letI : NormedAddCommGroup (V (I := I)) := (H z).toNormedAddCommGroup hP
    letI : SeminormedAddCommGroup (V (I := I)) := (H z).toSeminormedAddCommGroup hP.posSemidef
    letI : InnerProductSpace ℂ (V (I := I)) := (H z).toInnerProductSpace hP.posSemidef
    ∀ b : OrthonormalBasis I ℂ (V (I := I)),
      let g := kahlerRealCoordinateMetric C H
      coordinateScalarCurvature g (coordinateChristoffel g) (C.symm z) =
        ∑ i : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
          (kahlerRealOrthonormalFrame b i) (kahlerRealOrthonormalFrame b i) := by
  have hAdapt := adapted_frame_scalar_of_basis H z hP R hAll
  letI : NormedAddCommGroup (V (I := I)) := (H z).toNormedAddCommGroup hP
  letI : SeminormedAddCommGroup (V (I := I)) := (H z).toSeminormedAddCommGroup hP.posSemidef
  letI : InnerProductSpace ℂ (V (I := I)) := (H z).toInnerProductSpace hP.posSemidef
  letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
  intro b
  exact (hInv (kahlerRealOrthonormalFrame b).toBasis).trans (hAdapt b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In any unitary frame of a Kähler metric, the scalar Ricci trace is
exactly the real coordinate scalar curvature in its adapted coordinates. -/
theorem kahlerCoordinateScalar_eq_realRicciTrace_in_adapted_coordinates
    (H : V (I := I) → Mat (I := I)) (form : V (I := I) → V (I := I) [⋀^Fin 2]→L[ℝ] ℝ) (z : V (I := I))
    (hH : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 H x)
    (hPos : ∀ᶠ x in 𝓝 z, (H x).PosDef)
    (hClosed : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ form x ∧ extDeriv form x = 0)
    (hForm : ∀ᶠ x in 𝓝 z, ∀ i j : I, ∀ a b : ℂ,
      form x ![Pi.single i a,Pi.single j b] = (star a * H x i j * b).im) :
    let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z
    letI : NormedAddCommGroup (V (I := I)) := (H z).toNormedAddCommGroup hPos.self_of_nhds
    letI : SeminormedAddCommGroup (V (I := I)) := (H z).toSeminormedAddCommGroup hPos.self_of_nhds.posSemidef
    letI : InnerProductSpace ℂ (V (I := I)) := (H z).toInnerProductSpace hPos.self_of_nhds.posSemidef
    letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
    ∀ b : OrthonormalBasis I ℂ (V (I := I)),
      let C := kahlerBasisCoordinateEquiv (kahlerRealOrthonormalFrame b).toBasis
      let g := kahlerRealCoordinateMetric C H
      coordinateScalarCurvature g (coordinateChristoffel g) (C.symm z) =
        ∑ i : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
          (kahlerRealOrthonormalFrame b i) (kahlerRealOrthonormalFrame b i) := by
  exact adapted_frame_scalar_of_basis H z hPos.self_of_nhds
    (localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z)
    (fun B hB => kahlerCoordinateScalar_eq_adaptedRicciTrace H form z hH hPos hClosed hForm B hB)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In arbitrary real coordinates, the Kähler real Ricci trace equals
the scalar curvature of the underlying real Levi–Civita metric. -/
theorem kahlerCoordinateScalar_eq_realRicciTrace
    (C : E (J := J) ≃L[ℝ] V (I := I))
    (H : V (I := I) → Mat (I := I)) (form : V (I := I) → V (I := I) [⋀^Fin 2]→L[ℝ] ℝ) (z : V (I := I))
    (hH : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 H x)
    (hPos : ∀ᶠ x in 𝓝 z, (H x).PosDef)
    (hClosed : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ form x ∧ extDeriv form x = 0)
    (hForm : ∀ᶠ x in 𝓝 z, ∀ i j : I, ∀ a b : ℂ,
      form x ![Pi.single i a,Pi.single j b] = (star a * H x i j * b).im) :
    let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z
    letI : NormedAddCommGroup (V (I := I)) := (H z).toNormedAddCommGroup hPos.self_of_nhds
    letI : SeminormedAddCommGroup (V (I := I)) := (H z).toSeminormedAddCommGroup hPos.self_of_nhds.posSemidef
    letI : InnerProductSpace ℂ (V (I := I)) := (H z).toInnerProductSpace hPos.self_of_nhds.posSemidef
    ∀ b : OrthonormalBasis I ℂ (V (I := I)),
      let g := kahlerRealCoordinateMetric C H
      coordinateScalarCurvature g (coordinateChristoffel g) (C.symm z) =
        ∑ i : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
          (kahlerRealOrthonormalFrame b i) (kahlerRealOrthonormalFrame b i) := by
  have hEntries (i j : I) : ContDiffAt ℝ 2 (fun p => H p i j) z :=
    matrixEntry_contDiffAt i j hH.self_of_nhds
  exact arbitrary_frame_scalar_of_basis C H z hPos.self_of_nhds
    (localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z)
    (fun B hB => kahlerCoordinateScalar_eq_adaptedRicciTrace H form z hH hPos hClosed hForm B hB)
    (fun B => kahlerRealCoordinateScalar_invariant C (kahlerBasisCoordinateEquiv B) H z hEntries hPos)

set_option maxHeartbeats 1500000 in
/-- A scalar coefficient equal to every real Ricci trace is negative if
those traces are negative in every unitary frame. -/
theorem kahlerScalar_neg_of_frameTrace (H : Mat (I := I)) (hP : H.PosDef)
    (R : V (I := I) → V (I := I) → Mat (I := I)) (s : ℝ)
    (hEq : letI : NormedAddCommGroup (V (I := I)) := H.toNormedAddCommGroup hP
           letI : SeminormedAddCommGroup (V (I := I)) := H.toSeminormedAddCommGroup hP.posSemidef
           letI : InnerProductSpace ℂ (V (I := I)) := H.toInnerProductSpace hP.posSemidef
           ∀ b : OrthonormalBasis I ℂ (V (I := I)),
             s = ∑ i : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
               (kahlerRealOrthonormalFrame b i) (kahlerRealOrthonormalFrame b i))
    (hNeg : letI : NormedAddCommGroup (V (I := I)) := H.toNormedAddCommGroup hP
            letI : SeminormedAddCommGroup (V (I := I)) := H.toSeminormedAddCommGroup hP.posSemidef
            letI : InnerProductSpace ℂ (V (I := I)) := H.toInnerProductSpace hP.posSemidef
            ∀ b : OrthonormalBasis I ℂ (V (I := I)),
              (∑ i : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
                (kahlerRealOrthonormalFrame b i) (kahlerRealOrthonormalFrame b i)) < 0) : s < 0 := by
  letI : NormedAddCommGroup (V (I := I)) := H.toNormedAddCommGroup hP
  letI : SeminormedAddCommGroup (V (I := I)) := H.toSeminormedAddCommGroup hP.posSemidef
  letI : InnerProductSpace ℂ (V (I := I)) := H.toInnerProductSpace hP.posSemidef
  let b : OrthonormalBasis I ℂ (V (I := I)) :=
    (stdOrthonormalBasis ℂ (V (I := I))).reindex (Fintype.equivFinOfCardEq
      (show Fintype.card I = Module.finrank ℂ (V (I := I)) by simp)).symm
  exact lt_of_eq_of_lt (hEq b) (hNeg b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Negativity of the trace in every unitary frame gives negativity of
the coordinate scalar curvature, for any choice of real coordinates. -/
theorem kahlerCoordinateScalar_neg_of_realRicciTrace
    (C : E (J := J) ≃L[ℝ] V (I := I))
    (H : V (I := I) → Mat (I := I)) (form : V (I := I) → V (I := I) [⋀^Fin 2]→L[ℝ] ℝ) (z : V (I := I))
    (hH : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 2 H x)
    (hPos : ∀ᶠ x in 𝓝 z, (H x).PosDef)
    (hClosed : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ form x ∧ extDeriv form x = 0)
    (hForm : ∀ᶠ x in 𝓝 z, ∀ i j : I, ∀ a b : ℂ,
      form x ![Pi.single i a,Pi.single j b] = (star a * H x i j * b).im)
    (hAt : (H z).PosDef)
    (hNeg : let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z
            letI : NormedAddCommGroup (V (I := I)) := (H z).toNormedAddCommGroup hAt
            letI : SeminormedAddCommGroup (V (I := I)) := (H z).toSeminormedAddCommGroup hAt.posSemidef
            letI : InnerProductSpace ℂ (V (I := I)) := (H z).toInnerProductSpace hAt.posSemidef
            ∀ b : OrthonormalBasis I ℂ (V (I := I)),
              (∑ i : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
                (kahlerRealOrthonormalFrame b i) (kahlerRealOrthonormalFrame b i)) < 0) :
    let g := kahlerRealCoordinateMetric C H
    coordinateScalarCurvature g (coordinateChristoffel g) (C.symm z) < 0 := by
  exact kahlerScalar_neg_of_frameTrace (H z) hAt
    (localComplexConnectionCurvature (kahlerCoordinateMatrixConnection H) z) _
    (kahlerCoordinateScalar_eq_realRicciTrace C H form z hH hPos hClosed hForm) hNeg

end

end Uniruledness.AbelianCover
