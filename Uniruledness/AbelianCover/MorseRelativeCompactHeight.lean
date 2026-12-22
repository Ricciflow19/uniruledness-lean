import Uniruledness.AbelianCover.MorseDistinctCriticalValues

/-! Relative Morse heights on a compact subset with distinct
critical values, without requiring an index bound. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V (d + 1)) M]
  [IsManifold (J (d + 1)) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- A smooth height admits a perturbation supported in a prescribed
open region, with distinct critical values and nondegenerate
Hessians throughout the given compact subset. -/
theorem exists_relative_morse_height_on_compact_subset
    {f : M → ℝ} (hf : ContMDiff (J (d + 1)) R ∞ f)
    {K G : Set M} (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ g : M → ℝ, ContMDiff (J (d + 1)) R ∞ g ∧ EqOn g f Gᶜ ∧
      InjOn g {x ∈ K | mfderiv (J (d + 1)) R g x = 0} ∧
      ∀ x ∈ K, mfderiv (J (d + 1)) R g x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) g x) 0).det := by
  obtain ⟨h, hh, hEq, hMorse⟩ := exists_smooth_morse_perturbation_in_preferred_charts hf hK hG hKG
  have hNondeg (x : M) (hx : x ∈ K) (hc : mfderiv (J (d + 1)) R h x = 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) h x) 0).det :=
    isUnit_centeredMorseHessian_of_preferred_chart hh x hc (hMorse x hx)
  have hFinite := finite_nondegenerate_critical_points_on_compact hh hK rfl hNondeg
  obtain ⟨g, hg, hEq', hCrit, hDistinct, hHess⟩ :=
    exists_distinct_critical_values_on_compact_subset hh hK hG hFinite (fun _ hx => hKG hx.1)
  refine ⟨g, hg, hEq'.trans hEq, hDistinct, ?_⟩
  intro x hx hc
  have hx' : x ∈ {y ∈ K | mfderiv (J (d + 1)) R h y = 0} :=
    hCrit ▸ (show x ∈ {y ∈ K | mfderiv (J (d + 1)) R g y = 0} from ⟨hx, hc⟩)
  rw [hHess x hx hc]
  exact hNondeg x hx hx'.2

end

end Uniruledness.AbelianCover
