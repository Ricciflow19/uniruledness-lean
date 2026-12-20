import Uniruledness.AbelianCover.FramedTwoSphereSurgeryNativeTraceFlow
import Uniruledness.AbelianCover.EuclideanSixPSCMark

/-! The exact outgoing marked manifold of a native index-three
surgery trace has PSC whenever its incoming mark does. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev H := 𝓘(ℝ, Euc 6)
private abbrev S := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Core := sphere (0 : Euc 3) 1

variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace (Euc 6) M] [ChartedSpace (Euc 6) Y]
  [IsManifold H ∞ M] [IsManifold H ∞ Y]

set_option maxHeartbeats 9500000 in
/-- Positive scalar curvature passes through the original native
framed two-sphere surgery trace, using its actual marked levels. -/
theorem HasFramedTwoSphereSurgeryNativeTraceFlow.psc
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (attach : Core → M)
    (hTrace : HasFramedTwoSphereSurgeryNativeTraceFlow τ r attach Y)
    (hM : HasEuclideanSixPSC M) : HasEuclideanSixPSC Y := by
  obtain ⟨W, tW, cW, mW, hHaus, hSigma, f, p, hf, hp, hCrit, hPSC, _, hCompact,
    A₀, A₁, D₀, D₁, _, _, _, _, _, _, _, _⟩ := hTrace
  let := tW
  let := cW
  let := mW
  let : T2Space W := hHaus
  let : SigmaCompactSpace W := hSigma
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  have hOnly (x : W) (hx : mfderiv S R f x = 0) : x = p := by
    have h : x ∈ {z | mfderiv S R f z = 0} := hx
    rw [hCrit] at h
    exact mem_singleton_iff.mp h
  let l := -(τ + r ^ 2 / 2)
  let u := τ + r ^ 2 / 2
  have hr₂ := sq_pos_of_pos hr
  have hK := hCompact l u (by dsimp [l]; linarith) (by dsimp [u]; linarith)
  have hl : -τ ∈ Ioo l u := by dsimp [l, u]; constructor <;> linarith
  have hu : τ ∈ Ioo l u := by dsimp [l, u]; constructor <;> linarith
  have hReg (s : ℝ) (hs : s ≠ 0) (x : W) (hx : f x = s) : mfderiv S R f x ≠ 0 := by
    intro h
    rw [hOnly x h, hp] at hx
    exact hs hx.symm
  have hA₀ := A₀.psc_of_euclidean_mark hM D₀
  have hA₁ := psc_of_compact_morseBand f hf (d := 6) (by simp) hK
    (fun x hx y hy _ => (hOnly x hx.2).trans (hOnly y hy.2).symm)
    (fun x _ hx => (hOnly x hx).symm ▸ hPSC) hl hu (by linarith) (hReg (-τ) (neg_ne_zero.mpr hτ.ne'))
    (hReg τ hτ.ne') A₀ A₁ hA₀
  exact A₁.euclidean_mark_psc hA₁ D₁

end

end Uniruledness.AbelianCover
