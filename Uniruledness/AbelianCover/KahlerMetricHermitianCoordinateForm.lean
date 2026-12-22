import Uniruledness.AbelianCover.KahlerMetricBilinearForm
import Uniruledness.AbelianCover.KahlerCanonicalMetricOnAtlas

/-!
# The actual associated metric tensor in Hermitian coordinates
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Matrix
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

variable {I E M J : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace M]

private abbrev V := I → ℂ
private abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X [⋀^Fin 2]→L[ℝ] ℝ

/-- A Hermitian matrix associated to a two-form also represents its
associated real symmetric bilinear tensor. -/
theorem kahlerMetricBilinearFormMap_eq_hermitianRealPair
    (H : Matrix I I ℂ) (η : Form (V (I := I)))
    (hAssoc : ∀ i j : I, ∀ a b : ℂ,
      η ![Pi.single i a,Pi.single j b] = (star a * H i j * b).im) (u v : V (I := I)) :
    kahlerMetricBilinearFormMap η u v = hermitianRealPair H u v := by
  unfold hermitianRealPair
  rw [kahlerMetricBilinearFormMap_apply, hermitianCoordinateTwoForm_apply H η hAssoc,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm Complex.I, Complex.mul_I_im]

/-- The fixed complex-coordinate Hermitian matrix from an atlas form
represents the same bilinear metric on the original model space. -/
theorem atlasKahlerMetricBilinearForm_eq_hermitianRealPair
    {c : J → OpenPartialHomeomorph M E} {A : J → J → E → E →L[ℂ] E}
    (e : V (I := I) ≃L[ℂ] E) (η : closedChartTwoForms c A)
    (hJ : η ∈ realOneOneChartForms c A) (i : J) (x : E) (hx : x ∈ (c i).target)
    (u v : V (I := I)) :
    kahlerMetricBilinearFormMap (η.val i x) (e u) (e v) =
      hermitianRealPair (atlasKahlerHermitianMatrix e η i x) u v := by
  let α := kahlerFormInCoordinates e (η.val i x)
  have h := congrArg (fun Q : V (I := I) →L[ℝ] V (I := I) →L[ℝ] ℝ => Q u v)
    (kahlerMetricBilinearFormMap_pullback (η.val i x) e.toContinuousLinearMap)
  change kahlerMetricBilinearFormMap α u v = kahlerMetricBilinearFormMap (η.val i x) (e u) (e v) at h
  rw [← h]
  exact kahlerMetricBilinearFormMap_eq_hermitianRealPair _ α
    (hermitianMatrixFromKahlerForm_assoc α (kahlerFormInCoordinates_invariant e _ (hJ i x hx))) u v

end

end Uniruledness.AbelianCover
