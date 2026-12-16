import Uniruledness.AbelianCover.MorseTaylorMatrix

/-! At a critical point the Hessian transforms by congruence
under a smooth change of coordinates. -/

namespace Uniruledness.AbelianCover

open Filter Function Matrix
open scoped ContDiff Topology

noncomputable section

variable {n : ℕ}
private abbrev V (n : ℕ) := Fin n → ℝ

/-- Hessians depend only on the germ of the height function. -/
theorem morseHessianMatrix_congr_of_eventuallyEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : f =ᶠ[𝓝 x] g) : morseHessianMatrix f x = morseHessianMatrix g x := by
  unfold morseHessianMatrix
  rw [h.fderiv.fderiv_eq]

set_option maxHeartbeats 2200000 in
/-- The second-derivative chain rule at a critical point. -/
theorem secondFDeriv_comp_at_critical
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {e : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f (e x)) (he : ContDiffAt ℝ 2 e x)
    (hc : fderiv ℝ f (e x) = 0) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ e)) x v w =
      fderiv ℝ (fderiv ℝ f) (e x) (fderiv ℝ e x v) (fderiv ℝ e x w) := by
  have hChain : fderiv ℝ (f ∘ e) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (e y)).comp (fderiv ℝ e y) := by
    have hfe := he.continuousAt.eventually (hf.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))
    filter_upwards [he.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞), hfe] with y hE hF
    exact fderiv_comp y (hF.differentiableAt (by norm_num)) (hE.differentiableAt (by norm_num))
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (e x) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have he' : DifferentiableAt ℝ (fderiv ℝ e) x :=
    (he.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hProd := fderiv_clm_comp (hf'.comp x (he.differentiableAt (by norm_num))) he'
  change fderiv ℝ (fun y => (fderiv ℝ f (e y)).comp (fderiv ℝ e y)) x = _ at hProd
  rw [hChain.fderiv_eq, hProd, fderiv_comp x hf' (he.differentiableAt (by norm_num))]
  simp [hc]

/-- In coordinates the Hessian of the pullback is the usual
matrix congruence, with Jacobian on both sides. -/
theorem morseHessianMatrix_comp_at_critical {f : V n → ℝ} {e : V n → V n} {x : V n}
    (hf : ContDiffAt ℝ 2 f (e x)) (he : ContDiffAt ℝ 2 e x)
    (hc : fderiv ℝ f (e x) = 0) :
    let J := LinearMap.toMatrix' (fderiv ℝ e x).toLinearMap
    morseHessianMatrix (f ∘ e) x = Jᵀ * (morseHessianMatrix f (e x) * J) := by
  intro J
  ext i j
  let v : V n := Pi.single i 1
  let w : V n := Pi.single j 1
  let H := morseHessianMatrix f (e x)
  calc
    _ = fderiv ℝ (fderiv ℝ (f ∘ e)) x v w := by
      rw [← morseHessianMatrix_pair, ← coordinateMetricBilinearForm_apply, coordinateMetricBilinearForm_single]
    _ = (fderiv ℝ e x v) ⬝ᵥ (H *ᵥ (fderiv ℝ e x w)) := by
      rw [secondFDeriv_comp_at_critical hf he hc, morseHessianMatrix_pair]
    _ = (Jᵀ * (H * J)) i j := by
      rw [← coordinateMetricBilinearForm_single (Jᵀ * (H * J)), coordinateMetricBilinearForm_apply,
        ← mulVec_mulVec, dotProduct_transpose_mulVec, ← mulVec_mulVec]
      change _ = (H *ᵥ (J *ᵥ w)) ⬝ᵥ (J *ᵥ v)
      simp only [J, LinearMap.toMatrix'_mulVec]
      exact dotProduct_comm _ _

/-- A coordinate change with invertible differential preserves
nondegeneracy of the Hessian at a critical point. -/
theorem isUnit_morseHessianMatrix_comp_iff {f : V n → ℝ} {e : V n → V n} {x : V n}
    (hf : ContDiffAt ℝ 2 f (e x)) (he : ContDiffAt ℝ 2 e x)
    (hc : fderiv ℝ f (e x) = 0)
    (hJ : IsUnit (fderiv ℝ e x).det) :
    IsUnit (morseHessianMatrix (f ∘ e) x).det ↔ IsUnit (morseHessianMatrix f (e x)).det := by
  rw [morseHessianMatrix_comp_at_critical hf he hc, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix']
  have hne : LinearMap.det (fderiv ℝ e x).toLinearMap ≠ 0 := hJ.ne_zero
  simp only [isUnit_iff_ne_zero, mul_ne_zero_iff]
  exact ⟨fun h => h.2.1, fun h => ⟨hne, h, hne⟩⟩

end

end Uniruledness.AbelianCover
