import Uniruledness.AbelianCover.NormedLocalDiffeomorph
import Uniruledness.AbelianCover.OrthogonalGramNormalization

/-! Smooth orthonormalization of positive definite real Gram matrices. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff MatrixOrder Norms.L2Operator Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Mat (I : Type*) := Matrix I I ℝ

private theorem sylvester_eq_zero_of_posDef (S X : Mat I) (hS : S.PosDef)
    (hX : S * X + X * S = 0) : X = 0 := by
  have hP := hS.posSemidef.conjTranspose_mul_mul_same X
  have hQ := hS.posSemidef.mul_mul_conjTranspose_same X
  have hTrace := congrArg (fun A : Mat I => (Xᴴ * A).trace) hX
  rw [mul_add, ← mul_assoc, ← mul_assoc, trace_add, mul_zero, trace_zero] at hTrace
  have hCycle : ((Xᴴ * X) * S).trace = (X * S * Xᴴ).trace :=
    (trace_mul_cycle X S Xᴴ).symm
  rw [hCycle] at hTrace
  have hZero : (Xᴴ * S * X).trace = 0 := by linarith [hP.trace_nonneg, hQ.trace_nonneg]
  let R := CFC.sqrt S
  have hRS : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRH : Rᴴ = R := (CFC.sqrt_nonneg S).posSemidef.isHermitian.eq
  have hRI : IsUnit R := (CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).mpr hS.isUnit
  have hGram : (R * X)ᴴ * (R * X) = Xᴴ * S * X := by
    rw [conjTranspose_mul, hRH, ← hRS]
    simp only [mul_assoc]
  rw [← hGram, trace_conjTranspose_mul_self_eq_zero_iff] at hZero
  exact hRI.mul_left_cancel (hZero.trans (mul_zero R).symm)

private def squareLinearization (S : Mat I) : Mat I →L[ℝ] Mat I :=
  ContinuousLinearMap.mul ℝ (Mat I) S + (ContinuousLinearMap.mul ℝ (Mat I)).flip S

private theorem squareLinearization_apply (S X : Mat I) :
    squareLinearization S X = S * X + X * S := rfl

private theorem squareLinearization_injective (S : Mat I) (hS : S.PosDef) :
    Function.Injective (squareLinearization S) := by
  intro X Y h
  apply sub_eq_zero.mp
  apply sylvester_eq_zero_of_posDef S _ hS
  rw [← squareLinearization_apply, map_sub, h, sub_self]

private theorem hasFDerivAt_matrixSquare (S : Mat I) :
    HasFDerivAt (fun A : Mat I => A * A) (squareLinearization S) S := by
  have hId : HasFDerivAt (id : Mat I → Mat I) (ContinuousLinearMap.id ℝ (Mat I)) S := hasFDerivAt_id S
  have h := hId.mul' hId
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro X
  simp [squareLinearization, add_comm]

set_option maxHeartbeats 4400000 in
/-- On positive definite matrices, the positive square root is the
smooth local inverse of squaring at the positive root. -/
theorem gram_sqrt_contDiffWithinAt (S : Mat I) (hS : S.PosDef) :
    ContDiffWithinAt ℝ ∞ CFC.sqrt {G : Mat I | G.PosDef} S := by
  let R := CFC.sqrt S
  have hRS : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRI : IsUnit R := (CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).mpr hS.isUnit
  have hRP : R.PosDef := ((CFC.sqrt_nonneg S).posSemidef.posDef_iff_isUnit).mpr hRI
  let D := squareLinearization R
  have hD := squareLinearization_injective R hRP
  let L := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hD, LinearMap.injective_iff_surjective.mp hD⟩).toContinuousLinearEquiv
  have hSquare : ContDiff ℝ ∞ (fun A : Mat I => A * A) := contDiff_id.mul contDiff_id
  obtain ⟨e, he, hE, _, hInv⟩ := exists_normed_openLocalDiffeomorph (fun A : Mat I => A * A) R L
    (Eventually.of_forall fun _ => hSquare.contDiffAt) (hasFDerivAt_matrixSquare R)
  have hES : e R = S := (congrFun hE R).trans hRS
  have hST : S ∈ e.target := hES ▸ e.map_source he
  have hC : ContinuousWithinAt (CFC.sqrt : Mat I → Mat I) {G | G.PosDef} S :=
    gram_sqrt_continuousOn S hS.posSemidef |>.mono (fun _ h => (show PosDef _ from h).posSemidef)
  have hNear : ∀ᶠ G in 𝓝[{G : Mat I | G.PosDef}] S, CFC.sqrt G ∈ e.source :=
    hC.eventually (e.open_source.eventually_mem he)
  have hEq : CFC.sqrt =ᶠ[𝓝[{G : Mat I | G.PosDef}] S] e.symm := by
    filter_upwards [hNear, self_mem_nhdsWithin] with G hG hPD
    have hI : e (CFC.sqrt G) = G := (congrFun hE _).trans (CFC.sqrt_mul_sqrt_self G hPD.posSemidef.nonneg)
    exact (congrArg e.symm hI).symm.trans (e.left_inv hG) |>.symm
  exact ((hInv.contDiffAt (e.open_target.mem_nhds hST)).contDiffWithinAt).congr_of_eventuallyEq_of_mem
    hEq hS

/-- Positive inverse square roots vary smoothly within the positive
definite cone, so Gram orthonormalization preserves smooth families. -/
theorem gramNormalization_contDiffWithinAt (S : Mat I) (hS : S.PosDef) :
    ContDiffWithinAt ℝ ∞ gramNormalization {G : Mat I | G.PosDef} S := by
  have hInverse : ContDiffAt ℝ ∞ (Inv.inv : Mat I → Mat I) S := by
    obtain ⟨s, hs⟩ := hS.isUnit
    have hEq : (Inv.inv : Mat I → Mat I) = Ring.inverse :=
      funext fun A => Matrix.nonsing_inv_eq_ringInverse A
    rw [hEq, ← hs]
    exact contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) s
  exact (gram_sqrt_contDiffWithinAt S⁻¹ hS.inv).comp S hInverse.contDiffWithinAt
    (fun _ h => h.inv)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real matrix family is smooth for the operator norm if each
of its finitely many entries is smooth. -/
theorem l2Matrix_contDiffAt_of_entries (G : X → Mat I) (x : X)
    (hG : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x) :
    ContDiffAt ℝ ∞ G x := by
  let A : (I → I → ℝ) →L[ℝ] Mat I :=
    (show (I → I → ℝ) →ₗ[ℝ] Mat I from
      { toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }).toContinuousLinearMap
  have hF : ContDiffAt ℝ ∞ (fun y : X => (fun i j : I => G y i j)) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hG i j
  exact A.contDiff.contDiffAt.comp x hF

/-- Reading an entry of an operator-norm matrix is a smooth linear map. -/
theorem l2Matrix_entry_contDiffAt (G : X → Mat I) (x : X)
    (hG : ContDiffAt ℝ ∞ G x) (i j : I) :
    ContDiffAt ℝ ∞ (fun y => G y i j) x := by
  let A : Mat I →L[ℝ] ℝ :=
    (show Mat I →ₗ[ℝ] ℝ from
      { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }).toContinuousLinearMap
  exact A.contDiff.contDiffAt.comp x hG

/-- The positive inverse square root of a smooth positive Gram
family is smooth in the parameter. -/
theorem gramNormalization_contDiffAt_family (G : X → Mat I) (x : X)
    (hG : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hP : ∀ᶠ y in 𝓝 x, (G y).PosDef) :
    ContDiffAt ℝ ∞ (gramNormalization ∘ G) x := by
  let W : Set X := {y | (G y).PosDef}
  have hD := l2Matrix_contDiffAt_of_entries G x hG
  have hSm := (gramNormalization_contDiffWithinAt (G x) hP.self_of_nhds).comp x
    hD.contDiffWithinAt (show MapsTo G W {A | A.PosDef} from fun _ h => h)
  exact hSm.contDiffAt hP

end

end Uniruledness.AbelianCover
