import Uniruledness.AbelianCover.BoundarylessInteriorAtlas
import Uniruledness.AbelianCover.PositiveJacobianAtlas

/-! Restrict an oriented atlas to the boundaryless interior
and to open subsets of a full-model manifold. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

set_option maxHeartbeats 3800000 in
/-- Interior charts preserve the orientation of the original
charts with corners. -/
theorem positiveJacobianAtlas_boundarylessInterior (h : PositiveJacobianAtlas I M) :
    letI := boundarylessInteriorChartedSpace I (M := M)
    PositiveJacobianAtlas 𝓘(ℝ, E) (manifoldInteriorOpen I (M := M)) := by
  let := boundarylessInteriorChartedSpace I (M := M)
  apply positiveJacobianAtlas_self_iff.mpr
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ x hx
  let c₀ := interiorChart I p
  let d₀ := interiorChart I q
  let c₁ := extChartAt I p.val
  let d₁ := extChartAt I q.val
  have hInv (y : E) (hy : y ∈ c₀.target) : (c₀.symm y).val = c₁.symm y := by
    let P := (manifoldInteriorOpen I (M := M)).openPartialHomeomorphSubtypeCoe ⟨p⟩
    have hP : c₁.symm y ∈ P.target := hy.2
    exact P.right_inv hP
  have hx₁ : x ∈ c₁.target := hx.1.1.1
  have hx₂ : c₁.symm x ∈ d₁.source := by
    rw [← hInv x hx.1]
    exact hx.2.2.1
  have hxInt : x ∈ interior (range I) := by
    have hx' := hx.1.1.2
    change c₁ (c₁.symm x) ∈ interior (range I) at hx'
    rwa [c₁.right_inv hx₁] at hx'
  have hxNative : x ∈ I.symm ⁻¹' ((chartAt H p.val).symm.trans (chartAt H q.val)).source ∩ range I := by
    have hy : x ∈ I.symm ⁻¹' (chartAt H p.val).target ∩ range I := extChartAt_target I p.val ▸ hx₁
    refine ⟨⟨hy.1, ?_⟩, hy.2⟩
    have h₂ : c₁.symm x ∈ (chartAt H q.val).source := extChartAt_source I q.val ▸ hx₂
    exact h₂
  have hDet := h (chartAt H p.val) (chart_mem_atlas H p.val)
    (chartAt H q.val) (chart_mem_atlas H q.val) x hxNative
  change 0 < (fderivWithin ℝ (d₁ ∘ c₁.symm) (range I) x).toLinearMap.det at hDet
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxInt)] at hDet
  have hGerm : d₀ ∘ c₀.symm =ᶠ[𝓝 x] d₁ ∘ c₁.symm := by
    filter_upwards [(c₀.symm.trans d₀).open_source.eventually_mem hx] with z hz
    change d₁ (c₀.symm z).val = d₁ (c₁.symm z)
    rw [hInv z hz.1]
  change 0 < (fderiv ℝ (d₀ ∘ c₀.symm) x).toLinearMap.det
  rwa [hGerm.fderiv_eq]

omit [IsManifold I ∞ M] in
/-- The induced charts of an open subset retain the orientation of
their original charts, including along the model boundary. -/
theorem positiveJacobianAtlas_opens_withCorners
    (h : PositiveJacobianAtlas I M) (U : Opens M) : PositiveJacobianAtlas I U := by
  intro c hc d hd x hx
  change c ∈ ⋃ p : U, {chartAt H p} at hc
  change d ∈ ⋃ p : U, {chartAt H p} at hd
  obtain ⟨p, rfl⟩ := mem_iUnion.mp hc
  obtain ⟨q, rfl⟩ := mem_iUnion.mp hd
  let c₀ := chartAt H p
  let d₀ := chartAt H q
  let c₁ := chartAt H p.val
  let d₁ := chartAt H q.val
  have hInv (y : H) (hy : y ∈ c₀.target) : (c₀.symm y).val = c₁.symm y :=
    c₁.subtypeRestr_symm_apply ⟨p⟩ hy
  have ht : I.symm x ∈ (c₁.symm.trans d₁).source := by
    change I.symm x ∈ c₁.target ∧ c₁.symm (I.symm x) ∈ d₁.source
    refine ⟨c₁.subtypeRestr_target_subset ⟨p⟩ hx.1.1, ?_⟩
    have hQ : (c₀.symm (I.symm x)).val ∈ d₁.source := by
      have h' : c₀.symm (I.symm x) ∈ d₀.source := hx.1.2
      change c₀.symm (I.symm x) ∈ (d₁.subtypeRestr ⟨q⟩).source at h'
      rwa [d₁.subtypeRestr_source ⟨q⟩] at h'
    exact hInv _ hx.1.1 ▸ hQ
  have hNear : I.symm ⁻¹' c₀.target ∈ 𝓝[range I] x :=
    I.continuousOn_symm x hx.2 (c₀.open_target.mem_nhds hx.1.1)
  have hEq (y : E) (hy : I.symm y ∈ c₀.target) :
      (I ∘ d₀ ∘ c₀.symm ∘ I.symm) y = (I ∘ d₁ ∘ c₁.symm ∘ I.symm) y :=
    congrArg (I ∘ d₁) (hInv _ hy)
  have hGerm : (I ∘ d₀ ∘ c₀.symm ∘ I.symm) =ᶠ[𝓝[range I] x] (I ∘ d₁ ∘ c₁.symm ∘ I.symm) :=
    Filter.mem_of_superset hNear hEq
  change 0 < (fderivWithin ℝ (I ∘ d₀ ∘ c₀.symm ∘ I.symm) (range I) x).toLinearMap.det
  rw [hGerm.fderivWithin_eq (hEq x hx.1.1)]
  exact h c₁ (chart_mem_atlas H p.val) d₁ (chart_mem_atlas H q.val) x ⟨ht, hx.2⟩

/-- The induced charts of an open subset of a vector-space
model retain their orientation. -/
theorem positiveJacobianAtlas_opens {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace F X]
    (h : PositiveJacobianAtlas 𝓘(ℝ, F) X) (U : Opens X) : PositiveJacobianAtlas 𝓘(ℝ, F) U :=
  positiveJacobianAtlas_opens_withCorners 𝓘(ℝ, F) h U

end

end Uniruledness.AbelianCover
