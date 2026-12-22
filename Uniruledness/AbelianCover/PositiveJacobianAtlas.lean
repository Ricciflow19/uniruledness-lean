import Uniruledness.AbelianCover.RealLinearManifoldModel
import Mathlib.LinearAlgebra.Determinant

/-! Positively oriented smooth atlases, including atlases using a
model with boundary. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace M]

/-- Every transition of the atlas preserves the orientation of the
model vector space. Along the boundary the derivative is taken
within the model range. -/
def PositiveJacobianAtlas (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Prop :=
  ∀ c ∈ atlas H M, ∀ d ∈ atlas H M, ∀ x ∈ I.symm ⁻¹' (c.symm.trans d).source ∩ range I,
    0 < (fderivWithin ℝ (I ∘ (c.symm.trans d) ∘ I.symm) (range I) x).toLinearMap.det

variable [ChartedSpace E M]

/-- In the full vector-space model, the orientation condition is the
ordinary determinant condition on each chart overlap. -/
theorem positiveJacobianAtlas_self_iff :
    PositiveJacobianAtlas 𝓘(ℝ, E) M ↔
      ∀ c ∈ atlas E M, ∀ d ∈ atlas E M, ∀ x ∈ (c.symm.trans d).source,
        0 < (fderiv ℝ (d ∘ c.symm) x).toLinearMap.det := by
  simp only [PositiveJacobianAtlas, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    id_comp, comp_id, preimage_id, range_id, inter_univ, fderivWithin_univ,
    OpenPartialHomeomorph.coe_trans]

/-- Applying a fixed linear coordinate identification preserves the
positivity of every chart transition determinant. -/
theorem positiveJacobianAtlas_realLinearChartedSpace [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : PositiveJacobianAtlas 𝓘(ℝ, E) M) (L : E ≃L[ℝ] F) :
    letI := realLinearChartedSpace (M := M) L
    PositiveJacobianAtlas 𝓘(ℝ, F) M := by
  let := realLinearChartedSpace (M := M) L
  apply positiveJacobianAtlas_self_iff.mpr
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ x hx
  have hx' : L.symm x ∈ (c.symm.trans d).source := by
    simpa [realLinearModelChart] using hx
  let f : E → E := d ∘ c.symm
  have hf : DifferentiableAt ℝ f (L.symm x) := by
    have hs := contMDiffOn_of_mem_contDiffGroupoid ((contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hc hd)
    exact ((hs.contDiffOn.contDiffAt ((c.symm.trans d).open_source.mem_nhds hx')).differentiableAt (by simp))
  have hChain := L.hasFDerivAt.comp x (hf.hasFDerivAt.comp x L.symm.hasFDerivAt)
  change 0 < (fderiv ℝ (L ∘ f ∘ L.symm) x).toLinearMap.det
  rw [hChain.fderiv]
  change 0 < LinearMap.det (L.toLinearEquiv.toLinearMap ∘ₗ
    (fderiv ℝ f (L.symm x)).toLinearMap ∘ₗ L.toLinearEquiv.symm.toLinearMap)
  rw [LinearMap.det_conj _ L.toLinearEquiv]
  exact positiveJacobianAtlas_self_iff.mp h c hc d hd (L.symm x) hx'

end

end Uniruledness.AbelianCover
