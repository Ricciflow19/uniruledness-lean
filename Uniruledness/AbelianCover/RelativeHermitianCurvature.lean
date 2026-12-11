import Uniruledness.AbelianCover.HermitianDeterminantCurvature

/-!
# The curvature difference of two Hermitian metrics
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- A common change of frame cancels from the ratio of two Hermitian
determinant densities. -/
theorem hermitianDeterminantDensity_ratio_invariant (H G A : Matrix I I ℂ) (hA : A.det ≠ 0) :
    ((Aᴴ * H * A).det.re / (Aᴴ * G * A).det.re) = H.det.re / G.det.re := by
  rw [hermitianDeterminantDensity_change, hermitianDeterminantDensity_change]
  apply mul_div_mul_right
  rw [Complex.normSq_eq_norm_sq]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hA)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two positive densities have local curvature forms differing by
the exterior derivative of `dᶜ` of the logarithm of their ratio. -/
theorem curvatureDifference_eq_extDeriv_logRatio {a b : E → ℝ} {x : E}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (ha₀ : 0 < a x) (hb₀ : 0 < b x) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (a y))) x -
      extDeriv (complexPotentialOneForm (fun y => Real.log (b y))) x =
    extDeriv (complexPotentialOneForm (fun y => Real.log (a y / b y))) x := by
  let f (y : E) := Real.log (a y / b y)
  let g (y : E) := Real.log (b y)
  have hf : ContDiffAt ℝ 2 f x := (ha.div hb hb₀.ne').log (div_ne_zero ha₀.ne' hb₀.ne')
  have hg : ContDiffAt ℝ 2 g x := hb.log hb₀.ne'
  have haPos : ∀ᶠ t in 𝓝 (a x), t ∈ Set.Ioi (0 : ℝ) := isOpen_Ioi.eventually_mem ha₀
  have hbPos : ∀ᶠ t in 𝓝 (b x), t ∈ Set.Ioi (0 : ℝ) := isOpen_Ioi.eventually_mem hb₀
  have haNear : ∀ᶠ y in 𝓝 x, 0 < a y := ha.continuousAt.eventually haPos
  have hbNear : ∀ᶠ y in 𝓝 x, 0 < b y := hb.continuousAt.eventually hbPos
  have hEq : (fun y => Real.log (a y)) =ᶠ[𝓝 x] fun y => f y + g y := by
    filter_upwards [haNear, hbNear] with y hay hby
    change Real.log (a y) = Real.log (a y / b y) + Real.log (b y)
    rw [Real.log_div (ne_of_gt hay) (ne_of_gt hby), sub_add_cancel]
  have hForms : complexPotentialOneForm (fun y => Real.log (a y)) =ᶠ[𝓝 x]
      complexPotentialOneForm (fun y => f y + g y) := by
    filter_upwards [hEq.fderiv (𝕜 := ℝ)] with y hy
    simp only [complexPotentialOneForm, hy]
  rw [hForms.extDeriv_eq, extDeriv_complexPotentialOneForm_add hf hg]
  exact add_sub_cancel_right _ _

/-- The local determinant curvatures of two Hermitian metrics differ
by an exact form, with a potential independent of the common frame. -/
theorem hermitianDeterminantCurvature_difference_exact {H G : E → Matrix I I ℂ} {x : E}
    (hH : ContDiffAt ℝ 2 (fun y => (H y).det.re) x) (hG : ContDiffAt ℝ 2 (fun y => (G y).det.re) x)
    (hH₀ : 0 < (H x).det.re) (hG₀ : 0 < (G x).det.re) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x -
      extDeriv (complexPotentialOneForm (fun y => Real.log (G y).det.re)) x =
    extDeriv (complexPotentialOneForm (fun y => Real.log ((H y).det.re / (G y).det.re))) x :=
  curvatureDifference_eq_extDeriv_logRatio hH hG hH₀ hG₀

end

end Uniruledness.AbelianCover
