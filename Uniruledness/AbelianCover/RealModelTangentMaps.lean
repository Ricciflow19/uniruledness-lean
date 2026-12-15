import Uniruledness.AbelianCover.RealLinearManifoldModel
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Tangent maps of open inclusions and linear changes of manifold model. -/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- In the inherited tangent coordinates the inclusion of an open
submanifold has identity derivative. -/
theorem mfderiv_openSubset_val (U : Opens M) (p : U) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) p = ContinuousLinearMap.id ℝ E := by
  let c := chartAt E p
  let d := chartAt E p.1
  let x := c p
  have hx : x ∈ c.target := c.map_source (mem_chart_source _ _)
  have hEq : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p (Subtype.val : U → M) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_target.eventually_mem hx] with y hy
    change d ((c.symm y).1) = y
    exact c.right_inv hy
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) p :=
    (contMDiff_subtype_val (U := U) p).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
  rw [hd.mfderiv_abuse]
  change fderivWithin ℝ _ (Set.range (id : E → E)) x = _
  rw [range_id, fderivWithin_univ, hEq.fderiv_eq, fderiv_id]

/-- The identity map from the recharted manifold to the original one
has tangent map equal to the inverse linear model change. -/
theorem mfderiv_id_from_realLinearChartedSpace (L : E ≃L[ℝ] F) (p : M) :
    letI := realLinearChartedSpace (M := M) L
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (id : M → M) p = (L.symm : F →L[ℝ] E) := by
  let : ChartedSpace F M := realLinearChartedSpace (M := M) L
  let : IsManifold 𝓘(ℝ, F) ∞ M := realLinearChartedSpace_isManifold (M := M) L
  let c := chartAt E p
  let d := chartAt F p
  let x := d p
  have hx : x ∈ d.target := d.map_source (mem_chart_source _ _)
  have hEq : writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, E) p (id : M → M) =ᶠ[𝓝 x] L.symm := by
    filter_upwards [d.open_target.eventually_mem hx] with y hy
    change c (d.symm y) = L.symm y
    apply L.injective
    rw [L.apply_symm_apply]
    exact d.right_inv hy
  have hd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) (id : M → M) p :=
    (contMDiff_id_from_realLinearChartedSpace (M := M) (n := ∞) L p).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)
  rw [hd.mfderiv_abuse]
  change fderivWithin ℝ _ (Set.range (id : F → F)) x = _
  rw [range_id, fderivWithin_univ, hEq.fderiv_eq, L.symm.hasFDerivAt.fderiv]

end

end Uniruledness.AbelianCover
