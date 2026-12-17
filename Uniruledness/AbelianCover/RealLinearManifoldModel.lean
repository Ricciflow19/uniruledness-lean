import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Transporting a real manifold atlas along a linear model equivalence. -/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]

/-- Postcompose a chart by a continuous linear equivalence of models. -/
def realLinearModelChart (L : E ≃L[ℝ] F) (c : OpenPartialHomeomorph M E) : OpenPartialHomeomorph M F :=
  c.trans L.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem realLinearModelChart_source (L : E ≃L[ℝ] F) (c : OpenPartialHomeomorph M E) :
    (realLinearModelChart L c).source = c.source := by
  simp [realLinearModelChart, OpenPartialHomeomorph.trans_source]

@[simp] theorem realLinearModelChart_target (L : E ≃L[ℝ] F) (c : OpenPartialHomeomorph M E) :
    (realLinearModelChart L c).target = L.symm ⁻¹' c.target := by
  simp [realLinearModelChart]

/-- Keep the manifold and transport its charts to an equivalent real
normed model space. -/
@[instance_reducible]
def realLinearChartedSpace (L : E ≃L[ℝ] F) : ChartedSpace F M where
  atlas := realLinearModelChart L '' atlas E M
  chartAt x := realLinearModelChart L (chartAt E x)
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨chartAt E x, chart_mem_atlas E x, rfl⟩

omit [ChartedSpace E M] in
private theorem realLinearModelTransition_source (L : E ≃L[ℝ] F) (c d : OpenPartialHomeomorph M E) :
    ((realLinearModelChart L c).symm.trans (realLinearModelChart L d)).source =
      L.symm ⁻¹' (c.symm.trans d).source := by
  ext x
  simp [realLinearModelChart]

/-- The transported charts define a manifold of the same regularity. -/
theorem realLinearChartedSpace_isManifold (L : E ≃L[ℝ] F) {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] :
    letI := realLinearChartedSpace (M := M) L
    IsManifold 𝓘(ℝ, F) n M := by
  let : ChartedSpace F M := realLinearChartedSpace (M := M) L
  apply isManifold_of_contDiffOn
  intro c' d' hc' hd'
  rcases hc' with ⟨c, hc, rfl⟩
  rcases hd' with ⟨d, hd, rfl⟩
  have h := StructureGroupoid.compatible (contDiffGroupoid n 𝓘(ℝ, E)) hc hd
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
  have hTrans : ContDiffOn ℝ n (c.symm.trans d) (c.symm.trans d).source := by
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id, preimage_id, range_id, inter_univ] using h.1
  have hOn := L.contDiff.comp_contDiffOn (hTrans.comp L.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hLift : ContDiffOn ℝ n ((realLinearModelChart L c).symm.trans (realLinearModelChart L d))
      ((realLinearModelChart L c).symm.trans (realLinearModelChart L d)).source := by
    rw [realLinearModelTransition_source]
    exact hOn
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id, preimage_id, range_id, inter_univ] using hLift

/-- The identity is smooth from a real manifold to the manifold with
the transported real model. -/
theorem contMDiff_id_to_realLinearChartedSpace (L : E ≃L[ℝ] F) {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] :
    letI := realLinearChartedSpace (M := M) L
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n (id : M → M) := by
  let : ChartedSpace F M := realLinearChartedSpace (M := M) L
  let : IsManifold 𝓘(ℝ, F) n M := realLinearChartedSpace_isManifold (n := n) (M := M) L
  intro x
  let c := chartAt E x
  let d := chartAt F x
  have hc : x ∈ c.source := mem_chart_source E x
  have hd : L (c x) ∈ d.target := by
    change L (c x) ∈ (realLinearModelChart L c).target
    simp only [realLinearModelChart_target, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact c.map_source hc
  have hC : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n c x :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := n) (x := x) x hc).contMDiffAt (c.open_source.mem_nhds hc)
  have hD := (contMDiffOn_chart_symm (I := 𝓘(ℝ, F)) (n := n) (x := x) (L (c x)) hd).contMDiffAt
    (d.open_target.mem_nhds hd)
  have hL : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n L (c x) :=
    (L.contDiff : ContDiff ℝ n L).contDiffAt.contMDiffAt
  apply (hD.comp x (hL.comp x hC)).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hc] with y hy
  change y = c.symm (L.symm (L (c y)))
  rw [L.symm_apply_apply, c.left_inv hy]

/-- The identity is also smooth from the manifold with the transported
model back to the original real model. -/
theorem contMDiff_id_from_realLinearChartedSpace (L : E ≃L[ℝ] F) {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] :
    letI := realLinearChartedSpace (M := M) L
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) n (id : M → M) := by
  let : ChartedSpace F M := realLinearChartedSpace (M := M) L
  let : IsManifold 𝓘(ℝ, F) n M := realLinearChartedSpace_isManifold (n := n) (M := M) L
  intro x
  let c := chartAt E x
  let d := chartAt F x
  have hc : x ∈ c.source := mem_chart_source E x
  have hd : x ∈ d.source := mem_chart_source F x
  have hy : L.symm (d x) ∈ c.target := by
    change L.symm (L (c x)) ∈ c.target
    rw [L.symm_apply_apply]
    exact c.map_source hc
  have hD : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) n d x :=
    (contMDiffOn_chart (I := 𝓘(ℝ, F)) (n := n) (x := x) x hd).contMDiffAt (d.open_source.mem_nhds hd)
  have hC := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := n) (x := x) (L.symm (d x)) hy).contMDiffAt
    (c.open_target.mem_nhds hy)
  have hL : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) n L.symm (d x) :=
    (L.symm.contDiff : ContDiff ℝ n L.symm).contDiffAt.contMDiffAt
  apply (hC.comp x (hL.comp x hD)).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hc] with y hy
  change y = c.symm (L.symm (L (c y)))
  rw [L.symm_apply_apply, c.left_inv hy]

/-- Changing the linear model gives a diffeomorphism whose
underlying map is the identity. -/
def diffeomorphToRealLinearChartedSpace (L : E ≃L[ℝ] F) {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] :
    letI := realLinearChartedSpace (M := M) L
    M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ M := by
  let := realLinearChartedSpace (M := M) L
  exact
    { toEquiv := Equiv.refl M
      contMDiff_toFun := contMDiff_id_to_realLinearChartedSpace L
      contMDiff_invFun := contMDiff_id_from_realLinearChartedSpace L }

end

end Uniruledness.AbelianCover
