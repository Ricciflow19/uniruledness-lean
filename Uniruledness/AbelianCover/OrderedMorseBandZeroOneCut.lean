import Uniruledness.AbelianCover.OpenRegularEndedBandPathConnected
import Uniruledness.AbelianCover.IndexOrderedMorseBandCut

/-! The zero- and one-handle part of an index-ordered
connected Morse band is itself path connected. -/

namespace Uniruledness.AbelianCover

open Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- Choose a path connected lower band containing precisely
the zero- and one-handles of an index-ordered path connected
Morse band. Both the open and closed lower bands are path
connected. -/
theorem exists_pathConnected_zero_one_cut_of_index_ordered_morse_band
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := ι) f p) 0).det)
    {a b : ℝ} (hab : a < b)
    (hRa : ∀ x, f x = a → mfderiv (J ι) R f x ≠ 0)
    (hRb : ∀ x, f x = b → mfderiv (J ι) R f x ≠ 0)
    (hOrder : ∀ x y, mfderiv (J ι) R f x = 0 → mfderiv (J ι) R f y = 0 →
      f x < f y → morseCriticalIndex (I := ι) f x ≤ morseCriticalIndex (I := ι) f y)
    (hL : (f ⁻¹' {a}).Nonempty) (hPath : PathConnectedSpace (f ⁻¹' Icc a b)) :
    ∃ c ∈ Ioo a b,
      (∀ x, f x = c → mfderiv (J ι) R f x ≠ 0) ∧
      PathConnectedSpace (f ⁻¹' Icc a c) ∧ IsPathConnected (f ⁻¹' Ioo a c) ∧
      ∀ x, mfderiv (J ι) R f x = 0 → f x ∈ Icc a b →
        (f x < c ↔ morseCriticalIndex (I := ι) f x < 2) ∧
        (c < f x ↔ 2 ≤ morseCriticalIndex (I := ι) f x) := by
  obtain ⟨c, hc, hRc, hCut⟩ :=
    exists_regular_cut_of_index_ordered_morse_band f hab hFinite hDistinct hRa hRb hOrder 2
  have hIndex (x : M) (hx : f x ∈ Icc c b) (hCrit : mfderiv (J ι) R f x = 0) :
      2 ≤ morseCriticalIndex (I := ι) f x :=
    (hCut x hCrit ⟨hc.1.le.trans hx.1, hx.2⟩).2.mp
      (hx.1.lt_of_ne (fun h => hRc x h.symm hCrit))
  have hNonempty : (f ⁻¹' Icc a c).Nonempty := by
    obtain ⟨x, hx⟩ := hL
    have h : f x = a := hx
    exact ⟨x, ⟨h.ge, h.trans_le hc.1.le⟩⟩
  have hLower := pathConnectedSpace_lower_morse_band_of_indices_ge_two f hf hCompact hFinite hDistinct
    hMorse hc.1 hc.2 hRa hRb hRc hIndex hNonempty hPath
  exact ⟨c, hc, hRc, hLower,
    isPathConnected_open_height_band_of_regular_closed_band f hf hCompact hFinite hc.1 hRa hRc hLower, hCut⟩

end

end Uniruledness.AbelianCover
