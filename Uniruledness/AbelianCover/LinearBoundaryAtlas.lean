import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! The boundary atlas when the frontier of the model is a split
linear hyperplane, as for a manifold with boundary. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

/-- Linear coordinates on the frontier of a model with boundary,
together with a linear extension of the inverse coordinates. -/
structure LinearBoundaryCoordinates (I : ModelWithCorners ℝ E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  inclusion : F →L[ℝ] E
  project : E →L[ℝ] F
  left_inv : LeftInverse project inclusion
  range_inclusion : range inclusion = frontier (range I)

variable (B : LinearBoundaryCoordinates I F)

private theorem extendedChart_mem_modelFrontier_iff
    (c : OpenPartialHomeomorph M H) (hc : c ∈ atlas H M) (x : M) (hx : x ∈ c.source) :
    (c.extend I) x ∈ frontier (range I) ↔ I.IsBoundaryPoint x := by
  have hRange : (c.extend I) x ∈ range I := ⟨c x, rfl⟩
  have hInt : (c.extend I) x ∈ interior (range I) ↔ (c.extend I) x ∈ interior (c.extend I).target :=
    ⟨c.mem_interior_extend_target (c.map_source hx), fun hz =>
      c.interior_extend_target_subset_interior_range (I := I) hz⟩
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint,
    I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hc hx, ← hInt]
  simpa only [not_not] using (mem_interior_iff_notMem_frontier hRange).not.symm

private theorem include_project_of_modelFrontier {z : E} (hz : z ∈ frontier (range I)) :
    B.inclusion (B.project z) = z := by
  obtain ⟨w, rfl⟩ := B.range_inclusion.symm ▸ hz
  rw [B.left_inv w]

set_option maxHeartbeats 6100000 in
private def linearBoundaryChart (p : I.boundary M) :
    OpenPartialHomeomorph (I.boundary M) F := by
  classical
  let c := chartAt H p.1
  let e := c.extend I
  let U := {x : I.boundary M | x.1 ∈ c.source}
  let V := B.inclusion ⁻¹' e.target
  have hU : IsOpen U := c.open_source.preimage continuous_subtype_val
  have hV : IsOpen V := by
    change IsOpen (B.inclusion ⁻¹' (c.extend I).target)
    rw [c.extend_target, preimage_inter]
    have hRange : B.inclusion ⁻¹' range I = univ := by
      ext y
      constructor
      · intro _
        exact mem_univ y
      · intro _
        change B.inclusion y ∈ range I
        have hy : B.inclusion y ∈ range B.inclusion := mem_range_self y
        exact I.isClosed_range.frontier_subset (B.range_inclusion ▸ hy)
    rw [hRange, inter_univ]
    exact (c.open_target.preimage I.continuous_symm).preimage B.inclusion.continuous
  have hBack (y : F) (hy : y ∈ V) : I.IsBoundaryPoint (e.symm (B.inclusion y)) := by
    have hSrc := e.map_target hy
    have hcSrc : e.symm (B.inclusion y) ∈ c.source := OpenPartialHomeomorph.extend_source c (I := I) ▸ hSrc
    apply (extendedChart_mem_modelFrontier_iff I c (chart_mem_atlas H p.1) _ hcSrc).mp
    change e (e.symm (B.inclusion y)) ∈ frontier (range I)
    rw [e.right_inv hy]
    have hyRange : B.inclusion y ∈ range B.inclusion := mem_range_self y
    exact B.range_inclusion ▸ hyRange
  let f (x : I.boundary M) := B.project (e x.1)
  let g (y : F) : I.boundary M := if hy : y ∈ V then ⟨e.symm (B.inclusion y), hBack y hy⟩ else p
  have hf (x : I.boundary M) (hx : x ∈ U) : B.inclusion (f x) = e x.1 :=
    include_project_of_modelFrontier I B ((extendedChart_mem_modelFrontier_iff I c (chart_mem_atlas H p.1) x.1 hx).mpr x.2)
  refine
    { toFun := f
      invFun := g
      source := U
      target := V
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := hU
      open_target := hV
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    change B.inclusion (f x) ∈ e.target
    rw [hf x hx]
    exact e.map_source ((OpenPartialHomeomorph.extend_source c (I := I)).symm ▸ hx)
  · intro y hy
    change (g y).1 ∈ c.source
    simp only [g, dite_eq_left hy]
    exact OpenPartialHomeomorph.extend_source c (I := I) ▸ e.map_target hy
  · intro x hx
    have hF : f x ∈ V := by
      change B.inclusion (f x) ∈ e.target
      rw [hf x hx]
      exact e.map_source ((OpenPartialHomeomorph.extend_source c (I := I)).symm ▸ hx)
    change g (f x) = x
    simp only [g, dite_eq_left hF]
    exact Subtype.ext ((congrArg e.symm (hf x hx)).trans (e.left_inv ((OpenPartialHomeomorph.extend_source c (I := I)).symm ▸ hx)))
  · intro y hy
    change f (g y) = y
    simp only [f, g, dite_eq_left hy, e.right_inv hy, B.left_inv y]
  · exact B.project.continuous.comp_continuousOn
      ((c.continuousOn_extend (I := I)).comp continuous_subtype_val.continuousOn
        (fun _ hx => (OpenPartialHomeomorph.extend_source c (I := I)).symm ▸ hx))
  · have hCont : ContinuousOn (fun y => e.symm (B.inclusion y)) V :=
      c.continuousOn_extend_symm.comp B.inclusion.continuous.continuousOn (fun _ hy => hy)
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    refine hCont.congr fun y hy => ?_
    simp only [Function.comp_apply, g, dite_eq_left hy]

private theorem linearBoundaryChart_symm_coe (p : I.boundary M) (z : F)
    (hz : z ∈ (linearBoundaryChart I B p).target) :
    ((linearBoundaryChart I B p).symm z).1 = (extChartAt I p.1).symm (B.inclusion z) := by
  change ((linearBoundaryChart I B p).invFun z).1 = (extChartAt I p.1).symm (B.inclusion z)
  have hz' : z ∈ B.inclusion ⁻¹' (extChartAt I p.1).target := hz
  simp only [linearBoundaryChart]
  split
  · rfl
  · rename_i h
    exact (h hz').elim

/-- The common linear boundary model provides an atlas on the actual
boundary subset. -/
@[instance_reducible]
def linearBoundaryChartedSpace : ChartedSpace F (I.boundary M) where
  atlas := range (linearBoundaryChart I B)
  chartAt := linearBoundaryChart I B
  mem_chart_source p := mem_chart_source H p.1
  chart_mem_atlas p := mem_range_self p

/-- The boundary chart is the projection of the corresponding ambient
extended chart. -/
theorem linearBoundary_chartAt_apply (p q : I.boundary M) :
    letI := linearBoundaryChartedSpace I B (M := M)
    chartAt F p q = B.project (extChartAt I p.val q.val) := rfl

/-- The inverse boundary chart has the ambient inverse chart as its
underlying point, at the zero normal coordinate. -/
theorem linearBoundary_chartAt_symm_coe (p : I.boundary M) (z : F) :
    letI := linearBoundaryChartedSpace I B (M := M)
    z ∈ (chartAt F p).target →
      ((chartAt F p).symm z).val = (extChartAt I p.val).symm (B.inclusion z) :=
  linearBoundaryChart_symm_coe I B p z

set_option maxHeartbeats 6200000 in
/-- The boundary atlas is smooth on the full linear boundary model. -/
theorem linearBoundary_isManifold :
    letI := linearBoundaryChartedSpace I B (M := M)
    IsManifold 𝓘(ℝ, F) ∞ (I.boundary M) := by
  let := linearBoundaryChartedSpace I B (M := M)
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨q, rfl⟩ := hd
  let c₀ := linearBoundaryChart I B p
  let d₀ := linearBoundaryChart I B q
  let c₁ := extChartAt I p.1
  let d₁ := extChartAt I q.1
  let S := (c₀.symm.trans d₀).source
  have hC (z : F) (hz : z ∈ c₀.target) : (c₀.symm z).1 = c₁.symm (B.inclusion z) :=
    linearBoundaryChart_symm_coe I B p z hz
  have hD (x : I.boundary M) : d₀ x = B.project (d₁ x.1) := rfl
  have hSub : MapsTo B.inclusion S (c₁.symm.trans d₁).source := by
    intro x hx
    have hx₁ : x ∈ c₀.target := hx.1
    have hx₂ : c₀.symm x ∈ d₀.source := hx.2
    have hx' : (c₀.symm x).1 ∈ d₁.source := (OpenPartialHomeomorph.extend_source (chartAt H q.1) (I := I)).symm ▸ hx₂
    refine ⟨hx₁, ?_⟩
    change c₁.symm (B.inclusion x) ∈ d₁.source
    rwa [← hC x hx₁]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    preimage_id, range_id, inter_univ]
  change ContDiffOn ℝ ∞ (c₀.symm.trans d₀) S
  have hSm : ContDiffOn ℝ ∞ (B.project ∘ (d₁ ∘ c₁.symm) ∘ B.inclusion) S :=
    B.project.contDiff.comp_contDiffOn
      ((contDiffOn_ext_coord_change (I := I) (n := ∞) q.1 p.1).comp B.inclusion.contDiff.contDiffOn hSub)
  apply hSm.congr
  intro x hx
  change d₀ (c₀.symm x) = B.project (d₁ (c₁.symm (B.inclusion x)))
  rw [hD, hC x hx.1]

/-- In the boundary coordinates, inclusion is given by the linear
inclusion of the model's frontier. -/
theorem linearBoundary_contMDiff_inclusion :
    letI := linearBoundaryChartedSpace I B (M := M)
    ContMDiff 𝓘(ℝ, F) I ∞ (Subtype.val : I.boundary M → M) := by
  let := linearBoundaryChartedSpace I B (M := M)
  let := linearBoundary_isManifold I B (M := M)
  intro p
  let c := linearBoundaryChart I B p
  have hp : c p ∈ c.target := c.map_source (mem_chart_source H p.1)
  have hEq : writtenInExtChartAt 𝓘(ℝ, F) I p (Subtype.val : I.boundary M → M)
      =ᶠ[𝓝 (c p)] B.inclusion := by
    filter_upwards [c.open_target.eventually_mem hp] with z hz
    change (extChartAt I p.1) (c.symm z).1 = B.inclusion z
    rw [linearBoundaryChart_symm_coe I B p z hz]
    exact (extChartAt I p.1).right_inv hz
  rw [contMDiffAt_iff]
  exact ⟨continuous_subtype_val.continuousAt, (B.inclusion.contDiff.contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt⟩

/-- A map into the smooth boundary is smooth exactly when its
ambient representative is smooth. -/
theorem linearBoundary_contMDiff_into_iff {G K P : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
    (J : ModelWithCorners ℝ G K) (g : P → I.boundary M) :
    letI := linearBoundaryChartedSpace I B (M := M)
    ContMDiff J 𝓘(ℝ, F) ∞ g ↔ ContMDiff J I ∞ (Subtype.val ∘ g) := by
  let := linearBoundaryChartedSpace I B (M := M)
  let := linearBoundary_isManifold I B (M := M)
  refine ⟨fun h => (linearBoundary_contMDiff_inclusion I B).comp h, ?_⟩
  intro h p
  let c := linearBoundaryChart I B (g p)
  have hC : ContMDiffAt J 𝓘(ℝ, F) ∞ (c ∘ g) p :=
    let hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ B.project := B.project.contDiff.contMDiff
    (hP _).comp p (contMDiffAt_extChartAt (I := I) (n := ∞) (x := (g p).1) |>.comp p (h p))
  have hp : g p ∈ c.source := mem_chart_source H (g p).1
  have hInv : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ c.symm (c (g p)) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, F)) (n := ∞) (x := g p)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hp))
  have hCont : ContinuousAt g p := IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr (h p).continuousAt
  apply (hInv.comp p hC).congr_of_eventuallyEq
  filter_upwards [hCont.eventually (c.open_source.eventually_mem hp)] with y hy
  exact (c.left_inv hy).symm

end

end Uniruledness.AbelianCover
