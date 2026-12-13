import Mathlib.Analysis.Calculus.SmoothSeries
import Uniruledness.AbelianCover.ComplexCoordinateRegularity

/-!
# Locally normally convergent holomorphic series in finite coordinates
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set
open scoped BigOperators

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem coordNorm_le {n : ℕ} (L : V n →L[ℂ] E) {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ i : Fin n, ‖L (Pi.single i 1)‖ ≤ M) :
    ‖L‖ ≤ n * M := by
  refine L.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hM₀) (fun v => ?_)
  calc
    ‖L v‖ = ‖∑ i : Fin n, v i • L (Pi.single i 1)‖ := by
      have h : L v = ∑ i : Fin n, v i • L (Pi.single i 1) := by
        calc
          L v = L (∑ i : Fin n, v i • Pi.single i 1) := congrArg L (pi_eq_sum_univ' v)
          _ = _ := by simp only [map_sum, map_smul]
      rw [h]
    _ ≤ ∑ i : Fin n, ‖v i • L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖v‖ * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (hM i) (norm_nonneg _) (norm_nonneg _)
    _ = n * M * ‖v‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

variable [CompleteSpace E]

set_option maxHeartbeats 6800000 in
/-- A uniform bound on a polydisk controls the complex derivative
uniformly on the smaller concentric polydisk. -/
theorem norm_fderiv_complex_le_of_polydisk_bound {n : ℕ} {f : V n → E} {c : V n} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R)) (hM₀ : 0 ≤ M)
    (hM : ∀ x ∈ ball c R, ‖f x‖ ≤ M) {y : V n} (hy : y ∈ ball c (R / 4)) :
    ‖fderiv ℂ f y‖ ≤ (n : ℝ) * ((R / 2) * ((R / 4) ^ 2)⁻¹ * M) := by
  let ρ := R / 2
  let σ := R / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hσρ : σ < ρ := by dsimp [σ, ρ]; linarith
  have hyρ : y ∈ ball c ρ := ball_subset_ball hσρ.le hy
  have hNorm := (pi_norm_lt_iff hσ).mp (by simpa only [mem_ball, dist_eq_norm] using hy)
  apply coordNorm_le _ (by positivity)
  intro i
  have hC := complexDerivative_coordinate_circleIntegral isOpen_ball hf c hρ hρR
    (ball_subset_ball le_rfl) i hyρ
  have hB (w : ℂ) (hw : w ∈ sphere (c i) ρ) :
      ‖(1 / (w - y i) ^ 2) • f (Function.update y i w)‖ ≤ (σ ^ 2)⁻¹ * M := by
    have hW : Function.update y i w ∈ ball c R :=
      coordinateUpdate_mem_ball i hR hρR hyρ (sphere_subset_closedBall hw)
    have hY : dist (y i) (c i) < σ := by simpa only [dist_eq_norm, Pi.sub_apply] using hNorm i
    have hTriangle := dist_triangle w (y i) (c i)
    have hWdist : dist w (c i) = ρ := mem_sphere.mp hw
    have hDist : σ ≤ ‖w - y i‖ := by
      rw [← dist_eq_norm]
      rw [hWdist] at hTriangle
      dsimp [ρ, σ] at hTriangle hY ⊢
      linarith
    have hKernel : ‖(1 / (w - y i) ^ 2 : ℂ)‖ ≤ (σ ^ 2)⁻¹ := by
      rw [one_div, norm_inv, norm_pow]
      exact inv_le_inv₀ (pow_pos (hσ.trans_le hDist) 2) (pow_pos hσ 2) |>.mpr
        (pow_le_pow_left₀ hσ.le hDist 2)
    rw [norm_smul]
    exact mul_le_mul hKernel (hM _ hW) (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg hσ.le _))
  have hInt := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hB
  rw [hC, norm_smul] at hInt
  have hScale : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [hScale] at hInt
  exact (mul_le_mul_iff_right₀ Real.two_pi_pos).mp (by
    simpa only [mul_assoc] using hInt)

set_option maxHeartbeats 6500000 in
/-- A series of holomorphic functions in finitely many complex
coordinates is holomorphic where it has a summable local norm bound. -/
theorem differentiableOn_tsum_of_local_norm_bound {n : ℕ} {ι : Type*}
    {U : Set (V n)} (hU : IsOpen U) {f : ι → V n → E}
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hBound : ∀ c ∈ U, ∃ R > 0, ball c R ⊆ U ∧
      ∃ m : ι → ℝ, Summable m ∧ ∀ i x, x ∈ ball c R → ‖f i x‖ ≤ m i) :
    DifferentiableOn ℂ (fun x => ∑' i, f i x) U := by
  intro c hc
  obtain ⟨R, hR, hRU, m, hm, hBounds⟩ := hBound c hc
  let C : ℝ := (n : ℝ) * ((R / 2) * ((R / 4) ^ 2)⁻¹)
  have hσ : 0 < R / 4 := by positivity
  have hσR : R / 4 ≤ R := by linarith
  have hLoc : ball c (R / 4) ⊆ U := (ball_subset_ball hσR).trans hRU
  have hAt (i : ι) (y : V n) (hy : y ∈ ball c (R / 4)) :
      HasFDerivAt (f i) (fderiv ℂ (f i) y) y :=
    (((hf i) y (hLoc hy)).differentiableAt (hU.mem_nhds (hLoc hy))).hasFDerivAt
  have hDeriv (i : ι) (y : V n) (hy : y ∈ ball c (R / 4)) :
      ‖fderiv ℂ (f i) y‖ ≤ C * m i := by
    have h₀ := (norm_nonneg (f i c)).trans (hBounds i c (mem_ball_self hR))
    simpa only [C, mul_assoc] using
      norm_fderiv_complex_le_of_polydisk_bound hR ((hf i).mono hRU) h₀ (hBounds i) hy
  have hCenter : Summable (fun i => f i c) :=
    Summable.of_norm_bounded hm (fun i => hBounds i c (mem_ball_self hR))
  exact (hasFDerivAt_tsum_of_isPreconnected (hm.mul_left C) isOpen_ball
    (convex_ball c (R / 4)).isPreconnected hAt hDeriv (mem_ball_self hσ) hCenter
    (mem_ball_self hσ)).differentiableAt.differentiableWithinAt

end

end Uniruledness.AbelianCover
