import Uniruledness.AbelianCover.RiemannianCoordinateMetric
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! Reading the coefficients of native metrics using scaled chart inverses. -/

namespace Uniruledness.AbelianCover

open Bundle Matrix Set
open scoped ContDiff Manifold

noncomputable section

variable {I E M : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

/-- In a self model, the inverse preferred chart induces the tangent
coordinate change from its fixed chart to the current tangent fiber. -/
theorem mfderiv_real_chart_inverse (p : M) (x : E) (hx : x ∈ (chartAt E p).target) :
    let q := (chartAt E p).symm x
    mfderiv (Model E) (Model E) (chartAt E p).symm x = tangentCoordChange (Model E) p q q := by
  let c := chartAt E p
  let q := c.symm x
  have hd : MDifferentiableAt (Model E) (Model E) c.symm x :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx
  have hBase : extChartAt (Model E) p q = x := c.right_inv hx
  change mfderiv (Model E) (Model E) c.symm x = _
  rw [hd.mfderiv_abuse, tangentCoordChange_def, hBase]
  simp only [writtenInExtChartAt, extChartAt_self_eq, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, extChartAt_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm, id_eq,
    show (OpenPartialHomeomorph.refl E : E → E) = id from rfl]
  rfl

/-- The coefficient matrix in a linear basis pairs vectors by
mapping them through the scaled inverse chart to native tangent vectors. -/
theorem riemannianMetricCoordinateMatrix_pair_scaled_chartInverse
    (G : ContMDiffRiemannianMetric (Model E) ∞ E (TangentSpace (M := M) (Model E)))
    (p : M) (B : (I → ℝ) ≃L[ℝ] E) (x u w : I → ℝ) (hx : B x ∈ (chartAt E p).target) :
    let F : (I → ℝ) → M := (chartAt E p).symm ∘ B
    let D := mfderiv (Model (I → ℝ)) (Model E) F x
    u ⬝ᵥ (riemannianMetricCoordinateMatrix G p B x *ᵥ w) = G.inner (F x) (D u) (D w) := by
  let c := chartAt E p
  let F : (I → ℝ) → M := c.symm ∘ B
  let D : (I → ℝ) →L[ℝ] E := mfderiv (Model (I → ℝ)) (Model E) F x
  let A : E →L[ℝ] E := mfderiv (Model E) (Model E) c.symm (B x)
  have hC : MDifferentiableAt (Model E) (Model E) c.symm (B x) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx
  have hB : MDifferentiableAt (Model (I → ℝ)) (Model E) B x :=
    (B.differentiableAt : DifferentiableAt ℝ (B : (I → ℝ) → E) x).mdifferentiableAt
  have hBD : (mfderiv (Model (I → ℝ)) (Model E) B x : (I → ℝ) →L[ℝ] E) =
      (B : (I → ℝ) →L[ℝ] E) :=
    (mfderiv_eq_fderiv (f := B) (x := x)).trans B.hasFDerivAt.fderiv
  have hD : D = A.comp (B : (I → ℝ) →L[ℝ] E) :=
    (mfderiv_comp x hC hB).trans (congrArg (fun T : (I → ℝ) →L[ℝ] E => A.comp T) hBD)
  change u ⬝ᵥ (riemannianMetricCoordinateMatrix G p B x *ᵥ w) = G.inner (c.symm (B x)) (D u) (D w)
  rw [riemannianMetricCoordinateMatrix_pair, hD]
  change tangentMetricChartForm G p (c.symm (B x)) (B u) (B w) = G.inner (c.symm (B x)) (A (B u)) (A (B w))
  rw [show A = _ from mfderiv_real_chart_inverse p (B x) hx,
    tangentMetricChartForm_apply G p _ (c.map_target hx)]

end

end Uniruledness.AbelianCover
