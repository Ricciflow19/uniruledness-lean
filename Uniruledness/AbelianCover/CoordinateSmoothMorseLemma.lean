import Uniruledness.AbelianCover.MorseTaylorMatrix
import Uniruledness.AbelianCover.SmoothSymmetricCongruence

/-! The smooth Morse lemma with the Hessian as the constant quadratic form. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff Matrix.Norms.Operator Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V (I : Type*) := I → ℝ
private abbrev Mat (I : Type*) := Matrix I I ℝ

private def matrixAction : Mat I →L[ℝ] V I →L[ℝ] V I :=
  ((LinearMap.toContinuousLinearMap : (V I →ₗ[ℝ] V I) ≃ₗ[ℝ] V I →L[ℝ] V I).toLinearMap.comp
    (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

omit [DecidableEq I] in
private theorem matrixCongruence_quadratic (B Q : Mat I) (x : V I) :
    x ⬝ᵥ ((Bᵀ * Q * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (Q *ᵥ (B *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- A smooth function with a nondegenerate critical point has smooth
coordinates in which it equals its constant quadratic Taylor term
plus its critical value. The coordinate map has identity differential
at the critical point. -/
theorem exists_coordinateSmoothMorseChart (f : V I → ℝ) {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (ball (0 : V I) r)) (hCrit : fderiv ℝ f 0 = 0)
    (hNondegenerate : IsUnit (morseHessianMatrix f 0).det) :
    let Q := morseTaylorMatrix f 0
    ∃ e : OpenPartialHomeomorph (V I) (V I),
      0 ∈ e.source ∧ e 0 = 0 ∧ e.source ⊆ ball (0 : V I) r ∧
      HasFDerivAt (e : V I → V I) (ContinuousLinearMap.id ℝ (V I)) 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source, f x = f 0 + (e x) ⬝ᵥ (Q *ᵥ (e x)) := by
  intro Q
  have h0 : 0 ∈ ball (0 : V I) r := mem_ball_self hr
  have hQ : Q.IsSymm := morseTaylorMatrix_isSymm hf h0
  have hDet : IsUnit Q.det := by
    change IsUnit (morseTaylorMatrix f 0).det
    rw [morseTaylorMatrix_zero, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).pow _).mul hNondegenerate
  obtain ⟨B, hB₀, hBSmooth, hB⟩ := exists_smooth_symmetricCongruence Q hQ hDet
  let H (x : V I) := matrixSymmetrization (morseTaylorMatrix f x - Q)
  have hH₀ : H 0 = 0 := by change matrixSymmetrization (Q - Q) = 0; rw [sub_self, map_zero]
  have hA : ContDiffOn ℝ ∞ (fun x => morseTaylorMatrix f x - Q) (ball (0 : V I) r) :=
    (morseTaylorMatrix_contDiffOn_ball hf).sub contDiffOn_const
  have hHSmooth : ContDiffOn ℝ ∞ H (ball (0 : V I) r) :=
    (matrixSymmetrization (I := I)).contDiff.comp_contDiffOn hA
  have hH : Tendsto H (𝓝 0) (𝓝 0) :=
    hH₀ ▸ (hHSmooth.contDiffAt (isOpen_ball.mem_nhds h0)).continuousAt.tendsto
  let F (x : V I) := B (H x) *ᵥ x
  have hF₀ : F 0 = 0 := Matrix.mulVec_zero _
  have hF : ∀ᶠ x in 𝓝 (0 : V I), ContDiffAt ℝ ∞ F x := by
    filter_upwards [hH.eventually hBSmooth, isOpen_ball.eventually_mem h0] with x hx hxb
    have hBH : ContDiffAt ℝ ∞ (B ∘ H) x := hx.comp x (hHSmooth.contDiffAt (isOpen_ball.mem_nhds hxb))
    exact (((matrixAction (I := I)).contDiff.contDiffAt.comp x hBH).clm_apply contDiffAt_id)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ (V I)) 0 := by
    let W (x : V I) := matrixAction (B (H x))
    have hW : ContDiffAt ℝ ∞ W 0 :=
      (matrixAction (I := I)).contDiff.contDiffAt.comp 0
        ((hH.eventually hBSmooth).self_of_nhds.comp 0 (hHSmooth.contDiffAt (isOpen_ball.mem_nhds h0)))
    have hW₀ : W 0 = ContinuousLinearMap.id ℝ (V I) := by
      apply ContinuousLinearMap.ext
      intro v
      change B (H 0) *ᵥ v = v
      rw [hH₀, hB₀, one_mulVec]
    have hc := ((hW.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_id (0 : V I)))
    have hZ : (fderiv ℝ W 0).flip 0 = 0 :=
      ContinuousLinearMap.ext fun _ => by simp only [map_zero, zero_apply]
    change HasFDerivAt F ((W 0).comp (ContinuousLinearMap.id ℝ (V I)) + (fderiv ℝ W 0).flip 0) 0 at hc
    rwa [hW₀, hZ, add_zero, ContinuousLinearMap.id_comp] at hc
  obtain ⟨e, he, hE, hESm, hEInv⟩ :=
    exists_normed_openLocalDiffeomorph F 0 (ContinuousLinearEquiv.refl ℝ (V I)) hF hDF
  have hEq : ∀ᶠ x in 𝓝 (0 : V I), f x = f 0 + F x ⬝ᵥ (Q *ᵥ F x) := by
    filter_upwards [isOpen_ball.eventually_mem h0, hH.eventually hB] with x hx hBx
    have hDiff : (morseTaylorMatrix f x - Q).IsSymm := (morseTaylorMatrix_isSymm hf hx).sub hQ
    have hH' : (H x : Mat I) = morseTaylorMatrix f x - Q := matrixSymmetrization_eq hDiff
    have hC : (B (H x))ᵀ * Q * B (H x) = morseTaylorMatrix f x := by
      rw [hBx, hH', add_sub_cancel]
    rw [morseTaylorMatrix_quadratic hf hCrit hx, ← hC, matrixCongruence_quadratic]
  obtain ⟨U, hU, hUo, hU₀⟩ := _root_.mem_nhds_iff.mp ((isOpen_ball.eventually_mem h0).and hEq)
  let e' := e.restrOpen U hUo
  have hE' : (e' : V I → V I) = F := hE
  refine ⟨e', ⟨he, hU₀⟩, (congrFun hE' 0).trans hF₀, fun x hx => (hU hx.2).1,
    hE'.symm ▸ hDF, hESm.mono inter_subset_left, hEInv.mono inter_subset_left, ?_⟩
  intro x hx
  rw [show e' x = F x from congrFun hE' x]
  exact (hU hx.2).2

end

end Uniruledness.AbelianCover
