import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Smooth inverse charts on open neighborhoods of a regular point. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth germ with invertible differential admits an open inverse
chart on which both directions are smooth to all finite orders. -/
theorem exists_normed_openLocalDiffeomorph (f : E → F) (x : E) (L : E ≃L[ℝ] F)
    (hSmooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hDer : HasFDerivAt f (L : E →L[ℝ] F) x) :
    ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ (e : E → F) = f ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hx := hSmooth.self_of_nhds
  let e₀ := hx.toOpenPartialHomeomorph f hDer (by simp)
  have he₀ : x ∈ e₀.source := hx.mem_toOpenPartialHomeomorph_source hDer (by simp)
  have hn : range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈ 𝓝 (fderiv ℝ f x) := by
    rw [hDer.fderiv]
    exact L.nhds
  have hC : ContinuousAt (fderiv ℝ f) x := (hx.fderiv_right (m := ∞) (by simp)).continuousAt
  have hNear : {y | ContDiffAt ℝ ∞ f y ∧ fderiv ℝ f y ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)} ∈ 𝓝 x :=
    hSmooth.and (hC.eventually hn)
  obtain ⟨U, hU, hOpen, hxU⟩ := mem_nhds_iff.mp hNear
  let e := e₀.restrOpen U hOpen
  refine ⟨e, ⟨he₀, hxU⟩, rfl, ?_, ?_⟩
  · intro y hy
    exact (hU hy.2).1.contDiffWithinAt
  · intro y hy
    have h := hU ((e.map_target hy).2)
    obtain ⟨L', hL'⟩ := h.2
    have hD : HasFDerivAt f (L' : E →L[ℝ] F) (e.symm y) :=
      hL'.symm ▸ (h.1.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hD h.1).contDiffWithinAt

end

end Uniruledness.AbelianCover
