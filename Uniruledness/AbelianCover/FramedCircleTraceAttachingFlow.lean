import Uniruledness.AbelianCover.FramedCircleTraceNegativeDisk
import Uniruledness.AbelianCover.OneMarkedMorseChartFlow

/-! The attaching circle of a framed surgery trace runs into the
critical center under one ambient gradient-like flow. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev V (n : ℕ) := ℂ × Euc (n + 1)

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  {n : ℕ}

set_option maxHeartbeats 9300000 in
/-- The exact attaching marking gives the actual stable trajectories
of a complete ambient flow, including at the boundary of the disk. -/
theorem exists_framedCircleTrace_attachingCircle_flow
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f) {l u : ℝ}
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hRl : ∀ x, f x = l → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hRu : ∀ x, f x = u → mfderiv (J (I → ℝ)) R f x ≠ 0)
    {d : ℕ} (hDim : Fintype.card I = d + 1)
    (hM : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 → HasPSCMorseChart (I := I) f x d)
    {τ r s ε a : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (hLo : l < a - τ) (hHi : a < u) :
    let Y := circleSurgeryTraceHandle n (max (-(τ + r ^ 2)) (-τ - ε)) (τ + r ^ 2) (τ + 2 * s ^ 2)
    ∀ (y₀ : Y) (_h₀ : y₀.val = 0) (j : Y → M)
      (_hj : IsLocalDiffeomorph (J (V n)) (J (I → ℝ)) ∞ j) (_hInj : Injective j)
      (_hF : ∀ y, f (j y) = a + quadraticMorseFunction y.val)
      (_hCrit : mfderiv (J (I → ℝ)) R f (j y₀) = 0)
      (_hSep : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 → x ≠ j y₀ → f x ∉ Icc (a - τ) a)
      (m : Circle → M)
      (_hMark : ∀ z, ∃ y : Y, y.val = (negativeQuadraticMorseLevel τ hτ (z, (0 : Euc (n + 1)))).val ∧
        j y = m z),
      ∃ A : CompactGradientLikeFlow (D := I → ℝ) f,
        ∀ z : Circle,
          (∀ t ≥ 0, ∃ y : Y, y.val = (Real.exp (-t) • (Real.sqrt τ • z.val), 0) ∧
            A.flow (m z, t) = j y) ∧
          Tendsto (fun t => A.flow (m z, t)) atTop (𝓝 (j y₀)) := by
  intro Y y₀ h₀ j hj hInj hF hCrit hSep m hMark
  obtain ⟨c, _, hTarget, hInv, hp, hZero, hHeight, hc, hci, hQ, hDisk, hAtt⟩ :=
    exists_full_circleSurgeryTrace_negativeDisk_chart hτ hr hs hε f a y₀ h₀ j hj hInj hF m hMark
  have hP : f (j y₀) ∈ Icc l u := by rw [hHeight]; exact ⟨by linarith, hHi.le⟩
  have hRadius : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.le
  have hLow : l < f (j y₀) - (Real.sqrt τ) ^ 2 := by rwa [hHeight, hRadius]
  have hSep' (x : M) (hx : f x ∈ Icc l u) (hDx : mfderiv (J (I → ℝ)) R f x = 0) (hne : x ≠ j y₀) :
      f x ∉ Icc (f (j y₀) - (Real.sqrt τ) ^ 2) (f (j y₀)) := by
    rw [hHeight, hRadius]
    exact hSep x hx hDx hne
  obtain ⟨_, _, A, _, _, _, _, _, _, hPaths⟩ :=
    exists_marked_disk_flow_between_regular_levels f hf hK hRl hRu hDim hM (j y₀) hP hCrit
      c hp hZero hc hci hQ (Real.sqrt_nonneg _) hLow hSep' hDisk
  refine ⟨A, fun z => ?_⟩
  let w : ℂ := Real.sqrt τ • z.val
  have hW : ‖w‖ = Real.sqrt τ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mem_sphere_zero_iff_norm.mp z.property, mul_one]
  obtain ⟨hz, hCz⟩ := hAtt z
  have hMz : c.symm (w, 0) = m z := hCz ▸ c.left_inv hz
  obtain ⟨hFlow, hLimit⟩ := hPaths w hW.le
  refine ⟨?_, by simpa only [hMz] using hLimit⟩
  intro t ht
  have hWt : ‖Real.exp (-t) • w‖ ≤ Real.sqrt τ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hW]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hMem : (Real.exp (-t) • w, (0 : Euc (n + 1))) ∈ (Y : Set (V n)) := by
    rw [← hTarget]
    exact hDisk _ hWt
  let y : Y := ⟨(Real.exp (-t) • w, 0), hMem⟩
  exact ⟨y, rfl, ((congrArg (fun x => A.flow (x, t)) hMz.symm).trans (hFlow t ht)).trans (hInv y)⟩

end

end Uniruledness.AbelianCover
