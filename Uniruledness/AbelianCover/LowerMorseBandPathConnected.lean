import Uniruledness.AbelianCover.MorseBandRegularCutFillings
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Passing below handles of index at least two preserves
path connectedness of a regular-ended Morse band. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 8500000 in
/-- If all critical indices above a regular cut are at
least two, a nonempty lower band of a path connected
proper Morse band is path connected. -/
theorem pathConnectedSpace_lower_morse_band_of_indices_ge_two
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
      2 ≤ morseCriticalIndex («I» := ι) f y)
    (hNonempty : (f ⁻¹' Icc a c).Nonempty)
    (hSC : PathConnectedSpace (f ⁻¹' Icc a b)) :
    PathConnectedSpace (f ⁻¹' Icc a c) := by
  let K := f ⁻¹' Icc a b
  let L := f ⁻¹' Icc a c
  let i : C(L, K) := heightBandLowerInclusion f hcb.le
  let : PathConnectedSpace K := hSC
  have hFill (F : C(I^(Fin 1), K))
      (hF : ∀ x ∈ Cube.boundary (Fin 1), f (F x).val ≤ c) :
      ∃ G : C(I^(Fin 1), L), ∀ x ∈ Cube.boundary (Fin 1), (G x).val = (F x).val :=
    exists_cubical_filling_below_regular_morse_cut f hf hCompact hFinite hDistinct hMorse hac hcb
      hRegA hRegB hRegC (fun y hy h => (by decide : (1 : ℕ) < 2).trans_le (hIndex y hy h)) F hF
  refine ⟨hNonempty.to_subtype, fun x y => ?_⟩
  let p := PathConnectedSpace.somePath (i x) (i y)
  let F : C(I^(Fin 1), K) :=
    ⟨fun t => p (t 0), p.continuous.comp (continuous_apply _)⟩
  have hF (t : I^(Fin 1)) (ht : t ∈ Cube.boundary (Fin 1)) : f (F t).val ≤ c := by
    obtain ⟨k, hk⟩ := ht
    have h0 : k = 0 := Subsingleton.elim _ _
    subst k
    rcases hk with h | h
    · change f (p (t 0)).val ≤ c
      rw [h, p.source]
      exact x.property.2
    · change f (p (t 0)).val ≤ c
      rw [h, p.target]
      exact y.property.2
  obtain ⟨G, hG⟩ := hFill F hF
  let q : C(I, L) := ⟨fun t => G (fun _ => t), G.continuous.comp (continuous_pi fun _ => continuous_id)⟩
  refine ⟨{ toContinuousMap := q, source' := ?_, target' := ?_ }⟩
  · apply Subtype.ext
    exact (hG (fun _ => 0) ⟨0, Or.inl rfl⟩).trans (congrArg Subtype.val p.source)
  · apply Subtype.ext
    exact (hG (fun _ => 1) ⟨0, Or.inr rfl⟩).trans (congrArg Subtype.val p.target)

end

end Uniruledness.AbelianCover
