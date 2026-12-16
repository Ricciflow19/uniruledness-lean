import Uniruledness.AbelianCover.MorseBandLevelPathConnected
import Uniruledness.AbelianCover.FullLowerHeightCollarRetraction
import Uniruledness.AbelianCover.MorseSublevelPathConnected

/-! Regular levels in a collared band of index-one handles
are path connected when the incoming end is path connected. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {ι M P E Y : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [LocallyPathConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [TopologicalSpace P] [ChartedSpace Y P]
  {K : ModelWithCorners ℝ E Y}

private abbrev J (ι : Type) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- Obtain connectivity of a regular level by collapsing
the incoming tail and applying the high-index statement
to the reversed compact band. -/
theorem pathConnectedSpace_regular_level_of_collared_index_one_band
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a t : ℝ} (hat : a < t)
    (hDim : 3 ≤ Fintype.card ι)
    (hRa : ∀ x, f x = a → mfderiv (J ι) R f x ≠ 0)
    (hRt : ∀ x, f x = t → mfderiv (J ι) R f x ≠ 0)
    (hIndex : ∀ x, f x ∈ Icc a t → mfderiv (J ι) R f x = 0 → morseCriticalIndex («I» := ι) f x = 1)
    (L : HeightProductCollar (J ι) K (P := P) f a) (hL : L.CoversLowerSublevel)
    (hIn : PathConnectedSpace ↥(f ⁻¹' Iic a)) (hLevel : Nonempty {x : M // f x = t}) :
    PathConnectedSpace {x : M // f x = t} := by
  have hDim' : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
  have hPath := isPathConnected_morse_sublevel_of_no_minima f hf hat (hCompact a t)
    (isPathConnected_iff_pathConnectedSpace.mpr hIn) hDim'
    (fun x hx hp => ⟨hMorse x hp, by rw [hIndex x ⟨hx.1.le, hx.2⟩ hp]; decide⟩)
  let : PathConnectedSpace ↥(f ⁻¹' Iic t) := isPathConnected_iff_pathConnectedSpace.mp hPath
  obtain ⟨H, _⟩ := L.exists_retract_to_band hL hf.continuous hat.le
  exact pathConnectedSpace_heightBandUpperLevel_of_index_one f hf hCompact hFinite hDistinct hMorse
    hat hRa hRt hDim hIndex hLevel (pathConnectedSpace_of_homotopyEquiv H)

end

end Uniruledness.AbelianCover
