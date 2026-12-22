import Uniruledness.AbelianCover.AffinePerturbationCollision

/-! A scalar cutoff restricts an affine perturbation to its
support without losing independent point and tangent variation
where the cutoff is active. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap Function
open scoped ContDiff

noncomputable section

variable {X V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine feature vector multiplied by a scalar cutoff. -/
def cutoffAffineFeature (χ : X → ℝ) (s : X → V) (x : X) : V × ℝ :=
  χ x • (s x, 1)

/-- At a point where the cutoff is nonzero, adjust its
evaluation without changing a distinct point's evaluation. -/
theorem exists_cutoffAffineFeature_two_values
    {χ : X → ℝ} {s : X → V} {x y : X} (hSep : s x ≠ s y) (hχ : χ x ≠ 0) (w : E) :
    ∃ B : (V × ℝ) →L[ℝ] E, B (cutoffAffineFeature χ s x) = w ∧ B (cutoffAffineFeature χ s y) = 0 := by
  obtain ⟨B, hX, hY⟩ := exists_affinePerturbation_two_values hSep ((χ x)⁻¹ • w) (0 : E)
  refine ⟨B, ?_, ?_⟩
  · rw [cutoffAffineFeature, map_smul, hX, smul_smul, mul_inv_cancel₀ hχ, one_smul]
  · rw [cutoffAffineFeature, map_smul, hY, smul_zero]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiff_cutoffAffineFeature {χ : X → ℝ} {s : X → V} (hχ : ContDiff ℝ ∞ χ)
    (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ (cutoffAffineFeature χ s) :=
  hχ.smul (hs.prodMk contDiff_const)

theorem fderiv_cutoffAffineFeature_apply {χ : X → ℝ} {s : X → V} {x : X}
    (hχ : DifferentiableAt ℝ χ x) (hs : DifferentiableAt ℝ s x) (v : X) :
    fderiv ℝ (cutoffAffineFeature χ s) x v =
      (fderiv ℝ χ x v) • (s x, (1 : ℝ)) + χ x • (fderiv ℝ s x v, (0 : ℝ)) := by
  have hPair := hs.hasFDerivAt.prodMk (hasFDerivAt_const (1 : ℝ) x)
  have he := congrArg (fun L : X →L[ℝ] V × ℝ => L v)
    (hχ.hasFDerivAt.smul hPair).fderiv
  change fderiv ℝ (χ • fun y => (s y, (1 : ℝ))) x v = _
  simpa only [add_apply, smul_apply, ContinuousLinearMap.prod_apply,
    zero_apply, smulRight_apply, add_comm] using he

/-- At a point with active cutoff the feature variation can
prescribe its derivative in a direction while fixing its value. -/
theorem exists_cutoffAffineFeature_value_direction
    {χ : X → ℝ} {s : X → V} {x v : X}
    (hχD : DifferentiableAt ℝ χ x) (hsD : DifferentiableAt ℝ s x)
    (hχ : χ x ≠ 0) (hv : fderiv ℝ s x v ≠ 0) (w : E) :
    ∃ B : (V × ℝ) →L[ℝ] E, B (cutoffAffineFeature χ s x) = 0 ∧
      B (fderiv ℝ (cutoffAffineFeature χ s) x v) = w := by
  obtain ⟨B, hX, hV⟩ := exists_affinePerturbation_value_direction (s x) hv (0 : E) ((χ x)⁻¹ • w)
  refine ⟨B, ?_, ?_⟩
  · rw [cutoffAffineFeature, map_smul, hX, smul_zero]
  · rw [fderiv_cutoffAffineFeature_apply hχD hsD, map_add, map_smul, map_smul, hX, hV,
      smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hχ, one_smul]

/-- If the cutoff and its first derivative vanish at a point,
the perturbation preserves both value and differential there. -/
theorem linearFeaturePerturbation_eq_and_fderiv_eq_at_inactive_cutoff
    {χ : X → ℝ} {s : X → V} {x : X} {h : X → E}
    (hχD : DifferentiableAt ℝ χ x) (hsD : DifferentiableAt ℝ s x) (hh : DifferentiableAt ℝ h x)
    (hχ : χ x = 0) (hχ' : fderiv ℝ χ x = 0) (A : (V × ℝ) →L[ℝ] E) :
    linearFeaturePerturbedValue h (cutoffAffineFeature χ s) A x = h x ∧
      fderiv ℝ (linearFeaturePerturbedValue h (cutoffAffineFeature χ s) A) x = fderiv ℝ h x := by
  have hf := hχD.hasFDerivAt.smul (hsD.hasFDerivAt.prodMk (hasFDerivAt_const (1 : ℝ) x))
  have hPert := hh.hasFDerivAt.add (A.hasFDerivAt.comp x hf)
  refine ⟨by simp [linearFeaturePerturbedValue, cutoffAffineFeature, hχ], ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun L : X →L[ℝ] E => L v) hPert.fderiv
  change fderiv ℝ (linearFeaturePerturbedValue h (cutoffAffineFeature χ s) A) x v = _ at he
  rw [he]
  simp [hχ, hχ']

end

end Uniruledness.AbelianCover
