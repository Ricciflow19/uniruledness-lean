import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

/-! Restricting a complex manifold's scalar field gives the same
continuous tangent vectors in its real tangent bundle. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) 1 M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- Keep the coordinates of a tangent vector while restricting the
scalar field from complex to real. -/
def complexTangentToReal : TangentBundle 𝓘(ℂ, E) M → TangentBundle 𝓘(ℝ, E) M :=
  fun p => ⟨p.proj, p.2⟩

/-- The same local tangent coordinates make the restriction of
scalars continuous as a map of total spaces. -/
theorem complexTangentToReal_continuous : Continuous (complexTangentToReal (E := E) (M := M)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  have hC := (FiberBundle.continuousAt_totalSpace E
    (id : TangentBundle 𝓘(ℂ, E) M → TangentBundle 𝓘(ℂ, E) M) (x₀ := p)).mp continuousAt_id
  refine ⟨hC.1, ?_⟩
  apply hC.2.congr_of_eventuallyEq
  have hOpen := (chartAt E p.proj).open_source
  filter_upwards [hC.1.eventually (hOpen.mem_nhds (mem_chart_source E p.proj))] with q hq
  simp only [complexTangentToReal, TangentBundle.trivializationAt_apply, id_eq,
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have hD := (𝓘(ℂ, E)).contDiffWithinAt_extendCoordChange' (n := 1)
    (IsManifold.subset_maximalAtlas (achart E q.proj).property)
    (IsManifold.subset_maximalAtlas (achart E p.proj).property)
    (mem_chart_source E q.proj) hq
  have hDiff : DifferentiableAt ℂ ((chartAt E p.proj).extend 𝓘(ℂ, E) ∘ ((chartAt E q.proj).extend 𝓘(ℂ, E)).symm)
      ((chartAt E q.proj).extend 𝓘(ℂ, E) q.proj) := by
    apply differentiableWithinAt_univ.mp
    simpa only [ModelWithCorners.range_eq_univ, coe_achart, ModelWithCorners.extendCoordChange,
      PartialEquiv.coe_trans] using hD.differentiableWithinAt one_ne_zero
  exact DFunLike.congr_fun (hDiff.fderiv_restrictScalars (𝕜 := ℝ)) q.2

end

end Uniruledness.AbelianCover
