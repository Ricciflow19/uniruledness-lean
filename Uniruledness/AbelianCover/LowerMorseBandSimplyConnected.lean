import Uniruledness.AbelianCover.LowerMorseBandFundamentalGroupInjection
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Passing below handles of index at least three preserves
simple connectedness of a regular-ended Morse band. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 11000000 in
/-- If a compact proper Morse band is simply connected and
every critical point above a regular cut has index at
least three, its nonempty lower band is simply connected. -/
theorem simplyConnectedSpace_lower_morse_band_of_high_indices
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hRegA : ∀ y, f y = a → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y = b → mfderiv (J ι) R f y ≠ 0)
    (hRegC : ∀ y, f y = c → mfderiv (J ι) R f y ≠ 0)
    (hIndex : ∀ y, f y ∈ Icc c b → mfderiv (J ι) R f y = 0 →
      3 ≤ morseCriticalIndex («I» := ι) f y)
    (hNonempty : (f ⁻¹' Icc a c).Nonempty)
    (hSC : SimplyConnectedSpace (f ⁻¹' Icc a b)) :
    SimplyConnectedSpace (f ⁻¹' Icc a c) := by
  let : SimplyConnectedSpace (f ⁻¹' Icc a b) := hSC
  apply simply_connected_iff_paths_homotopic'.mpr
  constructor
  · exact pathConnectedSpace_lower_morse_band_of_indices_ge_two f hf hCompact hFinite hDistinct hMorse
      hac hcb hRegA hRegB hRegC (fun y hy h => (by decide : (2 : ℕ) ≤ 3).trans (hIndex y hy h))
      hNonempty inferInstance
  · intro x y p q
    apply path_homotopic_of_map_heightBandLowerInclusion f hf hCompact hFinite hDistinct hMorse
      hac hcb hRegA hRegB hRegC hIndex
    exact SimplyConnectedSpace.paths_homotopic _ _

end

end Uniruledness.AbelianCover
