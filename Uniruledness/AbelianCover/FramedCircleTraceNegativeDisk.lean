import Uniruledness.AbelianCover.CircleSurgeryTraceLevelPieces
import Uniruledness.AbelianCover.OpenParametrizationChart

/-! The full open quadratic patch of a spliced circle trace
contains the whole disk from its center to the attaching circle. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev V (n : ℕ) := ℂ × Euc (n + 1)

variable {n : ℕ}

/-- All radial trajectories from the attaching circle to its center
are contained in the retained open handle patch. -/
theorem circleSurgeryTrace_negativeDisk_subset_handle
    {τ r s ε : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (z : ℂ) (hz : ‖z‖ ≤ Real.sqrt τ) :
    (z, (0 : Euc (n + 1))) ∈ circleSurgeryTraceHandle n
      (max (-(τ + r ^ 2)) (-τ - ε)) (τ + r ^ 2) (τ + 2 * s ^ 2) := by
  have hSq := (sq_le_sq₀ (norm_nonneg z) (Real.sqrt_nonneg τ)).mpr hz
  rw [Real.sq_sqrt hτ.le] at hSq
  change quadraticMorseFunction (z, (0 : Euc (n + 1))) ∈
    Ioo (max (-(τ + r ^ 2)) (-τ - ε)) (τ + r ^ 2) ∧
    quadraticMorseSquaredRadius (z, (0 : Euc (n + 1))) < τ + 2 * s ^ 2
  simp only [quadraticMorseFunction, quadraticMorseSquaredRadius, norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide),
    zero_sub, add_zero]
  exact ⟨⟨max_lt (by linarith [sq_pos_of_pos hr]) (by linarith),
    by linarith [sq_nonneg ‖z‖, sq_pos_of_pos hr]⟩, by linarith [sq_pos_of_pos hs]⟩

/-- At zero normal coordinate the marked lower disk parametrization
sends the attaching circle to the boundary of the negative disk. -/
theorem circleSurgeryTrace_negativeDisk_boundaryCoordinates {τ : ℝ} (hτ : 0 < τ) (z : Circle) :
    (negativeQuadraticMorseLevel τ hτ (z, (0 : Euc (n + 1)))).val = (Real.sqrt τ • z.val, 0) := by
  change (Real.sqrt (τ + ‖(0 : Euc (n + 1))‖ ^ 2) • z.val, (0 : Euc (n + 1))) = _
  simp

variable {W E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace W] [ChartedSpace E W]

set_option maxHeartbeats 6200000 in
/-- Read the marked attaching circle and the full negative disk in a
single chart of the assembled height. Its inverse is the given patch map. -/
theorem exists_full_circleSurgeryTrace_negativeDisk_chart
    {τ r s ε : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (F : W → ℝ) (a : ℝ) :
    let Y := circleSurgeryTraceHandle n (max (-(τ + r ^ 2)) (-τ - ε)) (τ + r ^ 2) (τ + 2 * s ^ 2)
    ∀ (y₀ : Y) (_h₀ : y₀.val = 0) (j : Y → W)
      (_hj : IsLocalDiffeomorph (J (V n)) (J E) ∞ j) (_hInj : Injective j)
      (_hF : ∀ y, F (j y) = a + quadraticMorseFunction y.val)
      (m : Circle → W)
      (_hMark : ∀ z, ∃ y : Y, y.val = (negativeQuadraticMorseLevel τ hτ (z, (0 : Euc (n + 1)))).val ∧
        j y = m z),
      ∃ c : OpenPartialHomeomorph W (V n),
        c.source = range j ∧ c.target = (Y : Set (V n)) ∧ (∀ y : Y, c.symm y.val = j y) ∧
        j y₀ ∈ c.source ∧ c (j y₀) = 0 ∧ F (j y₀) = a ∧
        ContMDiffOn (J E) (J (V n)) ∞ c c.source ∧ ContMDiffOn (J (V n)) (J E) ∞ c.symm c.target ∧
        (∀ x ∈ c.source, F x = F (j y₀) + quadraticMorseFunction (c x)) ∧
        (∀ z : ℂ, ‖z‖ ≤ Real.sqrt τ → (z, (0 : Euc (n + 1))) ∈ c.target) ∧
        ∀ z : Circle, m z ∈ c.source ∧ c (m z) = (Real.sqrt τ • z.val, 0) := by
  intro Y y₀ h₀ j hj hInj hF m hMark
  obtain ⟨c, hS, hT, hC, hInv, hp, hZero, hc, hci, hQ⟩ :=
    exists_full_quadratic_chart_of_open_parametrization Y y₀ h₀ j hj hInj F hF
  have hHeight : F (j y₀) = a := by rw [hF, h₀]; simp [quadraticMorseFunction]
  refine ⟨c, hS, hT, hInv, hp, hZero, hHeight, hc, hci, hQ, ?_, ?_⟩
  · intro z hz
    rw [hT]
    exact circleSurgeryTrace_negativeDisk_subset_handle hτ hr hs hε z hz
  · intro z
    obtain ⟨y, hy, hJ⟩ := hMark z
    refine ⟨hS.symm ▸ ⟨y, hJ⟩, ?_⟩
    rw [← hJ, hC, hy, circleSurgeryTrace_negativeDisk_boundaryCoordinates]

end

end Uniruledness.AbelianCover
