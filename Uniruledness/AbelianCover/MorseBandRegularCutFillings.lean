import Uniruledness.AbelianCover.MorseBandCubicalFillings

/-! Transfer cubical fillings below a regular cut using
small critical-value-free neighborhoods of the levels. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

/-- A regular height of a smooth function with finitely many
critical values has a closed interval of regular heights. -/
theorem exists_closed_regular_height_window (f : M → ℝ)
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (r : ℝ) (hr : ∀ y, f y = r → mfderiv (J ι) R f y ≠ 0) :
    ∃ δ > 0, ∀ y, f y ∈ Icc (r - δ) (r + δ) → mfderiv (J ι) R f y ≠ 0 := by
  let Crit := f '' {p | mfderiv (J ι) R f p = 0}
  have hCrit : IsClosed Crit := (hFinite.image f).isClosed
  have hR : r ∈ Critᶜ := by
    rintro ⟨y, hy, heq⟩
    exact hr y heq hy
  obtain ⟨δ, hδ, hSub⟩ := Metric.mem_nhds_iff.mp (hCrit.isOpen_compl.mem_nhds hR)
  refine ⟨δ / 2, half_pos hδ, fun y hy h => ?_⟩
  have hBall : f y ∈ ball r δ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact (hSub hBall) ⟨y, h, rfl⟩

/-- Choose one regular window size for two end levels
and a regular cut, keeping the three windows separated. -/
theorem exists_separated_regular_height_windows
    (f : M → ℝ) (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hRegA : ∀ y, f y = a → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y = b → mfderiv (J ι) R f y ≠ 0)
    (hRegC : ∀ y, f y = c → mfderiv (J ι) R f y ≠ 0) :
    ∃ η > 0, a + η ≤ c - η ∧ c + η ≤ b - η ∧
      (∀ y, f y ∈ Icc (a - η) (a + η) → mfderiv (J ι) R f y ≠ 0) ∧
      (∀ y, f y ∈ Icc (b - η) (b + η) → mfderiv (J ι) R f y ≠ 0) ∧
      (∀ y, f y ∈ Icc (c - η) (c + η) → mfderiv (J ι) R f y ≠ 0) := by
  obtain ⟨δa, hδa, hWa⟩ := exists_closed_regular_height_window f hFinite a hRegA
  obtain ⟨δb, hδb, hWb⟩ := exists_closed_regular_height_window f hFinite b hRegB
  obtain ⟨δc, hδc, hWc⟩ := exists_closed_regular_height_window f hFinite c hRegC
  let η := min (min δa δb) (min δc (min ((c - a) / 2) ((b - c) / 2)))
  have hη : 0 < η := lt_min (lt_min hδa hδb)
    (lt_min hδc (lt_min (half_pos (sub_pos.mpr hac)) (half_pos (sub_pos.mpr hcb))))
  have hηa : η ≤ δa := (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ δb := (min_le_left _ _).trans (min_le_right _ _)
  have hηc : η ≤ δc := (min_le_right _ _).trans (min_le_left _ _)
  have hSep₁ : a + η ≤ c - η := by
    have h := (min_le_right (min δa δb) _).trans
      ((min_le_right δc _).trans (min_le_left ((c - a) / 2) ((b - c) / 2)))
    dsimp [η]
    linarith
  have hSep₂ : c + η ≤ b - η := by
    have h := (min_le_right (min δa δb) _).trans
      ((min_le_right δc _).trans (min_le_right ((c - a) / 2) ((b - c) / 2)))
    dsimp [η]
    linarith
  exact ⟨η, hη, hSep₁, hSep₂,
    (fun y hy => hWa y ⟨by linarith [hy.1], by linarith [hy.2]⟩),
    (fun y hy => hWb y ⟨by linarith [hy.1], by linarith [hy.2]⟩),
    (fun y hy => hWc y ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩

/-- Transfer a cubical filling across a high-index part of a
proper Morse band when the ends and the cut are regular. -/
theorem exists_cubical_filling_below_regular_morse_cut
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
    {d : ℕ}
    (hIndex : ∀ y, f y ∈ Icc c b → mfderiv (J ι) R f y = 0 →
      d < morseCriticalIndex («I» := ι) f y)
    (F : C(I^(Fin d), ↥(f ⁻¹' Icc a b)))
    (hF : ∀ x ∈ Cube.boundary (Fin d), f (F x).val ≤ c) :
    ∃ G : C(I^(Fin d), ↥(f ⁻¹' Icc a c)),
      ∀ x ∈ Cube.boundary (Fin d), (G x).val = (F x).val := by
  obtain ⟨η, hη, hSep₁, hSep₂, hWa, hWb, hWc⟩ :=
    exists_separated_regular_height_windows f hFinite hac hcb hRegA hRegB hRegC
  exact exists_cubical_filling_in_lower_morse_band f hf hCompact hFinite hDistinct hMorse
    hη hSep₁ hSep₂ hWa hWb hWc hIndex F hF

end

end Uniruledness.AbelianCover
