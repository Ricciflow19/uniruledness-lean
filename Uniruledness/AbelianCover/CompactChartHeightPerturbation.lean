import Uniruledness.AbelianCover.MorseRegularityParameterStability

/-! Extend a smooth compactly supported perturbation in a
coordinate chart by zero on the rest of the manifold. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D Z M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev R := Model ℝ

/-- Add a smooth perturbation supported in a compact
coordinate region, preserving the original height outside
its image. -/
theorem exists_compact_chart_height_perturbation
    {f : M → ℝ} (hf : ContMDiff (Model D) R ∞ f)
    (T : OpenPartialHomeomorph Z M)
    (hTi : ContMDiffOn (Model D) (Model Z) ∞ T.symm T.target)
    {A : Set Z} (hA : IsCompact A) (hAT : A ⊆ T.source)
    (Δ : Z → ℝ) (hΔ : ContDiff ℝ ∞ Δ) (hZero : ∀ z ∉ A, Δ z = 0) :
    let K := T '' A
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ IsCompact K ∧
      EqOn g f Kᶜ ∧ ∀ z ∈ T.source, g (T z) = f (T z) + Δ z := by
  classical
  dsimp only
  let K := T '' A
  have hK : IsCompact K := hA.image_of_continuousOn (T.continuousOn.mono hAT)
  let δ (x : M) := if x ∈ T.target then Δ (T.symm x) else 0
  have hδZero (x : M) (hx : x ∉ K) : δ x = 0 := by
    by_cases hxt : x ∈ T.target
    · have hz : T.symm x ∉ A := fun h => hx ⟨T.symm x, h, T.right_inv hxt⟩
      exact (ite_eq_left hxt).trans (hZero _ hz)
    · exact ite_eq_right hxt
  have hKT : K ⊆ T.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.map_source (hAT hz)
  have hSupp : tsupport δ ⊆ T.target :=
    (closure_minimal (show support δ ⊆ K from fun x hx => not_not.mp (fun hn => hx (hδZero x hn)))
      hK.isClosed).trans hKT
  have hδ : ContMDiff (Model D) R ∞ δ := by
    apply contMDiff_of_tsupport
    intro x hx
    have hxT := hSupp hx
    apply (hΔ.contMDiff.contMDiffAt.comp x
      (hTi.contMDiffAt (T.open_target.mem_nhds hxT))).congr_of_eventuallyEq
    filter_upwards [T.open_target.eventually_mem hxT] with y hy
    exact ite_eq_left hy
  refine ⟨f + δ, hf.add hδ, hK, ?_, ?_⟩
  · intro x hx
    simp only [Pi.add_apply, hδZero x hx, add_zero]
  · intro z hz
    change f (T z) + δ (T z) = _
    rw [show δ (T z) = Δ (T.symm (T z)) from ite_eq_left (T.map_source hz), T.left_inv hz]

end

end Uniruledness.AbelianCover
