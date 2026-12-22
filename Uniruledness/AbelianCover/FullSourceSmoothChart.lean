import Uniruledness.AbelianCover.PositiveJacobianAtlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! A chart covering the whole manifold specifies a positive smooth
atlas, also when its target is an open part of a model with boundary. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {M H K F E : Type*} [TopologicalSpace M] [TopologicalSpace H] [TopologicalSpace K]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Use a global open chart as the sole member of a manifold atlas. -/
@[instance_reducible]
def fullSourceChartedSpace (c : OpenPartialHomeomorph M H) (hc : c.source = univ) :
    ChartedSpace H M where
  atlas := {c}
  chartAt _ := c
  mem_chart_source x := hc.symm ▸ mem_univ x
  chart_mem_atlas _ := mem_singleton _

variable (I : ModelWithCorners ℝ F H) (c : OpenPartialHomeomorph M H) (hc : c.source = univ)

private theorem fullSourceChart_transition_eqOn :
    EqOn (I ∘ c.symm.trans c ∘ I.symm) id (I.symm ⁻¹' (c.symm.trans c).source ∩ range I) := by
  intro x hx
  change I (c (c.symm (I.symm x))) = x
  rw [c.right_inv hx.1.1, I.right_inv hx.2]

/-- Every transition in the singleton atlas is smoothly the identity
on its domain. -/
theorem fullSourceChartedSpace_isManifold :
    letI := fullSourceChartedSpace c hc
    IsManifold I ∞ M := by
  let := fullSourceChartedSpace c hc
  apply isManifold_of_contDiffOn
  rintro d e (hd : d ∈ ({c} : Set _)) (he : e ∈ ({c} : Set _))
  rw [mem_singleton_iff.mp hd, mem_singleton_iff.mp he]
  exact contDiffOn_id.congr (fullSourceChart_transition_eqOn I c)

/-- The sole chart fixes the orientation of the manifold it covers. -/
theorem positiveJacobianAtlas_fullSourceChartedSpace :
    letI := fullSourceChartedSpace c hc
    PositiveJacobianAtlas I M := by
  let := fullSourceChartedSpace c hc
  rintro d (hd : d ∈ ({c} : Set _)) e (he : e ∈ ({c} : Set _)) x hx
  rw [mem_singleton_iff.mp hd, mem_singleton_iff.mp he] at hx ⊢
  have hNear : I.symm ⁻¹' (c.symm.trans c).source ∈ 𝓝[range I] x :=
    I.continuousOn_symm x hx.2 ((c.symm.trans c).open_source.mem_nhds hx.1)
  have hEq : (I ∘ c.symm.trans c ∘ I.symm) =ᶠ[𝓝[range I] x] id :=
    Filter.mem_of_superset (inter_mem hNear self_mem_nhdsWithin) (fullSourceChart_transition_eqOn I c)
  rw [hEq.fderivWithin_eq (fullSourceChart_transition_eqOn I c hx),
    fderivWithin_id (I.uniqueDiffOn x hx.2)]
  simp

/-- If a global chart takes values in the interior of the model,
its atlas has no boundary points. -/
theorem fullSourceChartedSpace_isInteriorPoint
    (hInterior : ∀ y ∈ c.target, I y ∈ interior (range I)) (x : M) :
    letI := fullSourceChartedSpace c hc
    I.IsInteriorPoint x := by
  let := fullSourceChartedSpace c hc
  change I (c x) ∈ interior (range I)
  exact hInterior _ (c.map_source (hc.symm ▸ mem_univ x))

variable [ChartedSpace K M] {J : ModelWithCorners ℝ E K}

/-- A single global chart that is smooth in the original atlas gives
a smoothly equivalent singleton atlas. -/
theorem fullSourceChartedSpace_contMDiff_id
    (T : PartialDiffeomorph J I M H ∞) (hT : T.source = univ) :
    let old : ChartedSpace K M := inferInstance
    let new := fullSourceChartedSpace T.toOpenPartialHomeomorph hT
    @ContMDiff ℝ _ E _ _ K _ J M _ old F _ _ H _ I M _ new ∞ id ∧
    @ContMDiff ℝ _ F _ _ H _ I M _ new E _ _ K _ J M _ old ∞ id := by
  intros old new
  let : ChartedSpace H M := new
  let : IsManifold I ∞ M := fullSourceChartedSpace_isManifold I T.toOpenPartialHomeomorph hT
  constructor <;> intro x
  · have hx : x ∈ T.source := hT.symm ▸ mem_univ x
    have h₁ := T.contMDiffOn_toFun.contMDiffAt (T.open_source.mem_nhds hx)
    have h₂ := (contMDiffOn_chart_symm (I := I) (n := ∞) (x := x))
    change ContMDiffOn I I ∞ T.symm T.target at h₂
    have h := (h₂.contMDiffAt (T.open_target.mem_nhds (T.map_source hx))).comp x h₁
    have he : T.symm ∘ T = (id : M → M) := funext fun z => T.left_inv (hT.symm ▸ mem_univ z)
    exact he ▸ h
  · have hx : x ∈ T.source := hT.symm ▸ mem_univ x
    have h₁ := (contMDiffOn_chart (I := I) (n := ∞) (x := x))
    change ContMDiffOn I I ∞ T T.source at h₁
    have h₂ := T.contMDiffOn_invFun.contMDiffAt (T.open_target.mem_nhds (T.map_source hx))
    have h := h₂.comp x (h₁.contMDiffAt (T.open_source.mem_nhds hx))
    have he : T.symm ∘ T = (id : M → M) := funext fun z => T.left_inv (hT.symm ▸ mem_univ z)
    exact he ▸ h

end

end Uniruledness.AbelianCover
