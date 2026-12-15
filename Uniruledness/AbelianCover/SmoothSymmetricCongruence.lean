import Uniruledness.AbelianCover.NormedLocalDiffeomorph
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Smoothly reducing a family of symmetric forms to its central form. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Matrix.Norms.Operator Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The real vector space of symmetric matrices. -/
def realSymmetricMatrices (I : Type*) : Submodule ℝ (Matrix I I ℝ) :=
  LinearMap.ker ((Matrix.transposeLinearEquiv I I ℝ ℝ).toLinearMap - LinearMap.id)

private abbrev Mat (I : Type*) := Matrix I I ℝ
private abbrev Symm (I : Type*) := realSymmetricMatrices I

omit [Fintype I] [DecidableEq I] in
theorem realSymmetricMatrices_mem (A : Mat I) : A ∈ realSymmetricMatrices I ↔ A.IsSymm := by
  change Aᵀ - A = 0 ↔ Aᵀ = A
  exact sub_eq_zero

/-- Project onto symmetric real matrices by averaging with the transpose. -/
def matrixSymmetrization : Mat I →L[ℝ] Symm I :=
  LinearMap.toContinuousLinearMap <|
    ((2 : ℝ)⁻¹ • (LinearMap.id + (Matrix.transposeLinearEquiv I I ℝ ℝ).toLinearMap)).codRestrict
      (realSymmetricMatrices I) (fun A => (realSymmetricMatrices_mem _).mpr (by
        change ((2 : ℝ)⁻¹ • (A + Aᵀ))ᵀ = _
        rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
        rfl))

omit [DecidableEq I] in
theorem matrixSymmetrization_eq {A : Mat I} (hA : A.IsSymm) :
    (matrixSymmetrization A : Mat I) = A := by
  change (2 : ℝ)⁻¹ • (A + Aᵀ) = A
  rw [hA.eq, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private def symmetricCongruencePerturbation (Q : Mat I) (H : Symm I) : Symm I :=
  H + matrixSymmetrization ((4 : ℝ)⁻¹ • ((H : Mat I) * Q⁻¹ * (H : Mat I)))

private theorem symmetricCongruencePerturbation_contDiff (Q : Mat I) :
    ContDiff ℝ ∞ (symmetricCongruencePerturbation Q) := by
  let B : Symm I →L[ℝ] Mat I := (realSymmetricMatrices I).subtypeL
  have hB : ContDiff ℝ ∞ B := B.contDiff
  have hQuad : ContDiff ℝ ∞ (fun H => (4 : ℝ)⁻¹ • (B H * Q⁻¹ * B H)) :=
    (((hB.mul contDiff_const).mul hB).const_smul ((4 : ℝ)⁻¹))
  exact contDiff_id.add ((matrixSymmetrization (I := I)).contDiff.comp hQuad)

set_option synthInstance.maxHeartbeats 180000 in

set_option backward.isDefEq.respectTransparency false in
private theorem symmetricCongruencePerturbation_hasFDerivAt (Q : Mat I) :
    HasFDerivAt (symmetricCongruencePerturbation Q) (ContinuousLinearMap.id ℝ (Symm I)) 0 := by
  let B : Symm I →L[ℝ] Mat I := (realSymmetricMatrices I).subtypeL
  have hB : HasFDerivAt B B (0 : Symm I) := B.hasFDerivAt
  have hQuad : HasFDerivAt (fun H => (4 : ℝ)⁻¹ • (B H * Q⁻¹ * B H)) (0 : Symm I →L[ℝ] Mat I) (0 : Symm I) := by
    have h := ((hB.mul_const' Q⁻¹).mul' hB).const_smul ((4 : ℝ)⁻¹)
    simp only [map_zero, zero_mul, zero_smul, MulOpposite.op_zero, add_zero, smul_zero] at h
    exact h
  have h := (hasFDerivAt_id (0 : Symm I)).add ((matrixSymmetrization (I := I)).hasFDerivAt.comp 0 hQuad)
  let C : Mat I →L[ℝ] Symm I := matrixSymmetrization
  have hc : C.comp (0 : Symm I →L[ℝ] Mat I) = 0 :=
    ContinuousLinearMap.ext fun H => by change C 0 = 0; exact C.map_zero
  change HasFDerivAt (symmetricCongruencePerturbation Q)
    (ContinuousLinearMap.id ℝ (Symm I) + C.comp (0 : Symm I →L[ℝ] Mat I)) 0 at h
  have hId : ContinuousLinearMap.id ℝ (Symm I) + (0 : Symm I →L[ℝ] Symm I) =
      ContinuousLinearMap.id ℝ (Symm I) := ContinuousLinearMap.ext fun H => by
    change H + 0 = H
    exact add_zero H
  rw [hc, hId] at h
  exact h

private theorem symmetricCongruencePerturbation_apply (Q : Mat I) (hQ : Q.IsSymm) (H : Symm I) :
    (symmetricCongruencePerturbation Q H : Mat I) = (H : Mat I) + (4 : ℝ)⁻¹ • ((H : Mat I) * Q⁻¹ * (H : Mat I)) := by
  have hH : (H : Mat I).IsSymm := (realSymmetricMatrices_mem _).mp H.2
  have hS : (((4 : ℝ)⁻¹ • ((H : Mat I) * Q⁻¹ * (H : Mat I))) : Mat I).IsSymm := by
    change ((4 : ℝ)⁻¹ • ((H : Mat I) * Q⁻¹ * (H : Mat I)))ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, hH.eq, hQ.inv.eq, mul_assoc]
  change (H : Mat I) + ((matrixSymmetrization ((4 : ℝ)⁻¹ • ((H : Mat I) * Q⁻¹ * (H : Mat I))) : Symm I) : Mat I) = _
  rw [matrixSymmetrization_eq hS]

private def symmetricCongruenceFactor (Q : Mat I) (H : Symm I) : Mat I :=
  1 + (2 : ℝ)⁻¹ • (Q⁻¹ * (H : Mat I))

private theorem symmetricCongruenceFactor_eq (Q : Mat I) (hQ : Q.IsSymm) (hInv : IsUnit Q.det) (H : Symm I) :
    (symmetricCongruenceFactor Q H)ᵀ * Q * symmetricCongruenceFactor Q H =
      Q + (symmetricCongruencePerturbation Q H : Mat I) := by
  have hH : (H : Mat I).IsSymm := (realSymmetricMatrices_mem _).mp H.2
  rw [symmetricCongruencePerturbation_apply Q hQ H, symmetricCongruenceFactor, transpose_add, transpose_one,
    transpose_smul, transpose_mul, hH.eq, hQ.inv.eq]
  have hLeft : ((H : Mat I) * Q⁻¹) * Q = H := Matrix.nonsing_inv_mul_cancel_right Q _ hInv
  have hRight : Q * (Q⁻¹ * (H : Mat I)) = H := Matrix.mul_nonsing_inv_cancel_left Q _ hInv
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hLeft, hRight, smul_add, smul_smul]
  rw [show (2 : ℝ)⁻¹ * 2⁻¹ = 4⁻¹ by norm_num, ← mul_assoc (H : Mat I) Q⁻¹ (H : Mat I)]
  module

set_option maxHeartbeats 2100000 in
/-- Every small symmetric perturbation of a nondegenerate symmetric
form is congruent to it by a smoothly chosen matrix near the identity. -/
theorem exists_smooth_symmetricCongruence (Q : Mat I) (hQ : Q.IsSymm) (hInv : IsUnit Q.det) :
    ∃ B : Symm I → Mat I, B 0 = 1 ∧ (∀ᶠ H in 𝓝 (0 : Symm I), ContDiffAt ℝ ∞ B H) ∧
      ∀ᶠ H in 𝓝 (0 : Symm I), (B H)ᵀ * Q * B H = Q + (H : Mat I) := by
  let F := symmetricCongruencePerturbation Q
  have hF : ContDiff ℝ ∞ F := symmetricCongruencePerturbation_contDiff Q
  have hF₀ : F 0 = 0 := by simp [F, symmetricCongruencePerturbation]
  obtain ⟨e, he, hE, _, hInvSm⟩ := exists_normed_openLocalDiffeomorph F 0
    (ContinuousLinearEquiv.refl ℝ (Symm I)) (Filter.Eventually.of_forall (fun _ => hF.contDiffAt))
    (symmetricCongruencePerturbation_hasFDerivAt Q)
  have he₀ : e 0 = 0 := congrFun hE 0 |>.trans hF₀
  have hTgt : 0 ∈ e.target := he₀ ▸ e.map_source he
  have hInv₀ : e.symm 0 = 0 := (congrArg e.symm he₀).symm.trans (e.left_inv he)
  let G := symmetricCongruenceFactor Q
  let B := G ∘ e.symm
  have hG : ContDiff ℝ ∞ G := by
    let L : Symm I →L[ℝ] Mat I := (realSymmetricMatrices I).subtypeL
    exact contDiff_const.add ((contDiff_const.mul L.contDiff).const_smul ((2 : ℝ)⁻¹))
  refine ⟨B, ?_, ?_, ?_⟩
  · change G (e.symm 0) = 1
    simp [hInv₀, G, symmetricCongruenceFactor]
  · exact (e.open_target.eventually_mem hTgt).mono fun H hH =>
      hG.contDiffAt.comp H (hInvSm.contDiffAt (e.open_target.mem_nhds hH))
  · filter_upwards [e.open_target.eventually_mem hTgt] with H hH
    have hh : F (e.symm H) = H := (congrFun hE (e.symm H)).symm.trans (e.right_inv hH)
    exact (symmetricCongruenceFactor_eq Q hQ hInv (e.symm H)).trans
      (congrArg (fun z : Symm I => Q + (z : Mat I)) hh)

end

end Uniruledness.AbelianCover
