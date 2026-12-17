import Uniruledness.AbelianCover.SmoothBeltCircleCertificate
import Uniruledness.AbelianCover.FramedTubeOfOrientedEmbeddedCircle

/-! A smooth belt-crossing circle has a framed tube on
an oriented regular level, with the crossing retained. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance framedSmoothBeltCircleDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev Euc (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {r : ℕ} [ChartedSpace (Euc (r + 1)) M] [IsManifold (J (Euc (r + 1))) ∞ M]

/-- Frame the actual belt-crossing circle and retain
both the single intersection and its axis germ. -/
theorem exists_framed_tube_of_smooth_belt_circle
    (hr : 1 < r) (hOrient : PositiveJacobianAtlas (J (Euc (r + 1))) M)
    {axis : ℝ → M} {belt : Set M}
    (h : HasSmoothCircleCrossingBelt (F := Euc (r + 1)) axis belt) :
    ∃ R > 0, ∃ tube : OpenPartialHomeomorph (Circle × Euc r) M,
      tube.source = univ ×ˢ ball (0 : Euc r) R ∧
      ContMDiffOn ((𝓡 1).prod (J (Euc r))) (J (Euc (r + 1))) ∞ tube tube.source ∧
      ContMDiffOn (J (Euc (r + 1))) ((𝓡 1).prod (J (Euc r))) ∞ tube.symm tube.target ∧
      (∃ z : Circle, ∀ a : Circle, tube (a, 0) ∈ belt ↔ a = z) ∧
      ∃ (t₀ : ℝ) (θ : ℝ → ℝ), θ t₀ = 0 ∧ ContDiff ℝ ∞ θ ∧ 0 < deriv θ t₀ ∧
        (fun t => tube (Circle.exp (2 * Real.pi * t), 0)) =ᶠ[𝓝 t₀] axis ∘ θ := by
  obtain ⟨loop, hEmb, hSm, hImm, ⟨z, hz⟩, t₀, θ, hZero, hθ, hDer, hAxis⟩ := h
  have hInside (q : Circle) : loop q ∈ (J (Euc (r + 1))).interior M := by
    change extChartAt (J (Euc (r + 1))) (loop q) (loop q) ∈
      _root_.interior (range (J (Euc (r + 1))))
    rw [ModelWithCorners.range_eq_univ, interior_univ]
    exact mem_univ _
  obtain ⟨R, hR, T, hSrc, hCore, _, hT, hTi⟩ :=
    exists_framed_tube_of_oriented_embedded_circle hr (J (Euc (r + 1))) hOrient loop hSm
      hEmb.injective hImm hInside
  refine ⟨R, hR, T, hSrc, hT, hTi, ⟨z, ?_⟩, t₀, θ, hZero, hθ, hDer, ?_⟩
  · intro a
    rw [hCore]
    exact hz a
  · exact (Filter.EventuallyEq.of_eq (funext fun t => hCore (Circle.exp (2 * Real.pi * t)))).trans hAxis

end

end Uniruledness.AbelianCover
