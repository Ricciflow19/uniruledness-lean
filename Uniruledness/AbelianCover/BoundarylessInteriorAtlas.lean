import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Restrict a smooth manifold with corners to a boundaryless atlas on
its interior. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M]

/-- The open interior of a smooth manifold with corners. -/
def manifoldInteriorOpen : Opens M := ⟨I.interior M, I.isOpen_interior (n := ∞) (by simp)⟩

/-- Restrict an extended chart to the interior of the model range. -/
def interiorExtendedChart (e : OpenPartialHomeomorph M H) : OpenPartialHomeomorph M E := by
  let f := e.extend I
  let S := f ⁻¹' interior (range I)
  have hTarget : (f.restr S).target = f.target ∩ interior (range I) := by
    rw [PartialEquiv.restr_target]
    ext x
    change x ∈ f.target ∧ f (f.symm x) ∈ interior (range I) ↔ x ∈ f.target ∧ x ∈ interior (range I)
    constructor <;> rintro ⟨hx, hy⟩ <;> exact ⟨hx, by simpa only [f.right_inv hx] using hy⟩
  exact
    { toPartialEquiv := f.restr S
      open_source := e.isOpen_extend_preimage' isOpen_interior
      open_target := by
        rw [hTarget]
        change IsOpen ((e.extend I).target ∩ interior (range I))
        rw [e.extend_target, inter_assoc, inter_eq_right.mpr interior_subset]
        exact (e.open_target.preimage I.continuous_symm).inter isOpen_interior
      continuousOn_toFun := (e.continuousOn_extend (I := I)).mono inter_subset_left
      continuousOn_invFun := (e.continuousOn_extend_symm (I := I)).mono inter_subset_left }

def interiorChart (p : manifoldInteriorOpen I (M := M)) :
    OpenPartialHomeomorph (manifoldInteriorOpen I (M := M)) E :=
  ((manifoldInteriorOpen I (M := M)).openPartialHomeomorphSubtypeCoe ⟨p⟩).trans
    (interiorExtendedChart I (chartAt H p.1))

private theorem mem_interiorChart_source (p : manifoldInteriorOpen I (M := M)) :
    p ∈ (interiorChart I p).source := by
  have hp : p.1 ∈ ((chartAt H p.1).extend I).source := by
    rw [OpenPartialHomeomorph.extend_source]
    exact mem_chart_source H p.1
  exact ⟨mem_univ _, hp, p.2⟩

/-- The interior is charted by the original extended charts with
their targets restricted to the interior of the model. -/
@[instance_reducible]
def boundarylessInteriorChartedSpace : ChartedSpace E (manifoldInteriorOpen I (M := M)) where
  atlas := range (interiorChart I)
  chartAt := interiorChart I
  mem_chart_source := mem_interiorChart_source I
  chart_mem_atlas := fun p => mem_range_self p

set_option maxHeartbeats 4200000 in
/-- The restricted atlas gives the interior a smooth, boundaryless
manifold structure on the full real model space. -/
theorem boundarylessInterior_isManifold :
    letI := boundarylessInteriorChartedSpace I (M := M)
    IsManifold 𝓘(ℝ, E) ∞ (manifoldInteriorOpen I (M := M)) := by
  let := boundarylessInteriorChartedSpace I (M := M)
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨q, rfl⟩ := hd
  let c₀ := interiorChart I p
  let d₀ := interiorChart I q
  let c₁ := extChartAt I p.1
  let d₁ := extChartAt I q.1
  have hD (x : manifoldInteriorOpen I (M := M)) : d₀ x = d₁ x.1 := rfl
  have hCInv (x : E) (hx : x ∈ c₀.target) : (c₀.symm x).1 = c₁.symm x := by
    let i := (manifoldInteriorOpen I (M := M)).openPartialHomeomorphSubtypeCoe ⟨p⟩
    have hIn : c₁.symm x ∈ i.target := hx.2
    exact i.right_inv hIn
  have hSub : (c₀.symm.trans d₀).source ⊆ (c₁.symm.trans d₁).source := by
    intro x hx
    have hx₁ : x ∈ c₀.target := hx.1
    have hx₂ : c₀.symm x ∈ d₀.source := hx.2
    have hXt : x ∈ c₁.target := hx₁.1.1
    have hXs : (c₀.symm x).1 ∈ d₁.source := hx₂.2.1
    refine ⟨hXt, ?_⟩
    change c₁.symm x ∈ d₁.source
    rw [← hCInv x hx₁]
    exact hXs
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    preimage_id, range_id, inter_univ]
  apply ((contDiffOn_ext_coord_change (I := I) q.1 p.1).mono hSub).congr
  intro x hx
  change d₀ (c₀.symm x) = d₁ (c₁.symm x)
  rw [hD, hCInv x hx.1]

private theorem interior_inclusion_chartExpression (p : manifoldInteriorOpen I (M := M)) :
    letI := boundarylessInteriorChartedSpace I (M := M)
    writtenInExtChartAt 𝓘(ℝ, E) I p (Subtype.val : manifoldInteriorOpen I (M := M) → M)
      =ᶠ[𝓝 (interiorChart I p p)] id := by
  let := boundarylessInteriorChartedSpace I (M := M)
  let c := interiorChart I p
  have hp' : c p ∈ c.target := c.map_source (mem_interiorChart_source I p)
  filter_upwards [c.open_target.eventually_mem hp'] with x hx
  change extChartAt I p.1 (c.symm x).1 = x
  exact c.right_inv hx

set_option maxHeartbeats 3400000 in
/-- The interior inclusion is smooth from the boundaryless atlas to
the original manifold with corners. -/
theorem boundarylessInterior_contMDiff_inclusion :
    letI := boundarylessInteriorChartedSpace I (M := M)
    ContMDiff 𝓘(ℝ, E) I ∞ (Subtype.val : manifoldInteriorOpen I (M := M) → M) := by
  let := boundarylessInteriorChartedSpace I (M := M)
  let := boundarylessInterior_isManifold I (M := M)
  intro p
  rw [contMDiffAt_iff]
  exact ⟨continuous_subtype_val.continuousAt,
    (contDiffAt_id.congr_of_eventuallyEq (interior_inclusion_chartExpression I p)).contDiffWithinAt⟩

/-- In the corresponding tangent coordinates, the differential of
the inclusion of the interior is the identity. -/
theorem boundarylessInterior_mfderiv_inclusion (p : manifoldInteriorOpen I (M := M)) :
    letI := boundarylessInteriorChartedSpace I (M := M)
    (mfderiv 𝓘(ℝ, E) I (Subtype.val : manifoldInteriorOpen I (M := M) → M) p : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
  let := boundarylessInteriorChartedSpace I (M := M)
  let := boundarylessInterior_isManifold I (M := M)
  have hF := (hasFDerivAt_id (𝕜 := ℝ) (interiorChart I p p)).congr_of_eventuallyEq
    (interior_inclusion_chartExpression I p)
  have hM : HasMFDerivAt 𝓘(ℝ, E) I (Subtype.val : manifoldInteriorOpen I (M := M) → M) p
      (ContinuousLinearMap.id ℝ E) :=
    ⟨continuous_subtype_val.continuousAt, hF.hasFDerivWithinAt⟩
  exact hM.mfderiv

/-- Near the coordinate of an interior point, the new inverse chart
is the old inverse chart with its image regarded in the interior. -/
theorem boundarylessInterior_symm_chart_germ
    (p : manifoldInteriorOpen I (M := M)) :
    letI := boundarylessInteriorChartedSpace I (M := M)
    (fun z : E => ((chartAt E p).symm z).1) =ᶠ[𝓝 (extChartAt I p.1 p.1)]
      (extChartAt I p.1).symm := by
  let := boundarylessInteriorChartedSpace I (M := M)
  let c := interiorChart I p
  have hp : extChartAt I p.1 p.1 ∈ c.target := c.map_source (mem_interiorChart_source I p)
  filter_upwards [c.open_target.eventually_mem hp] with z hz
  let j := (manifoldInteriorOpen I (M := M)).openPartialHomeomorphSubtypeCoe ⟨p⟩
  have hIn : (extChartAt I p.1).symm z ∈ j.target := hz.2
  exact j.right_inv hIn

set_option maxHeartbeats 4100000 in
/-- A map into the boundaryless interior is smooth exactly when it
is smooth as a map into the ambient manifold. -/
theorem boundarylessInterior_contMDiff_into_iff
    {F K P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
    (J : ModelWithCorners ℝ F K) (g : P → manifoldInteriorOpen I (M := M)) :
    letI := boundarylessInteriorChartedSpace I (M := M)
    ContMDiff J 𝓘(ℝ, E) ∞ g ↔ ContMDiff J I ∞ (Subtype.val ∘ g) := by
  let := boundarylessInteriorChartedSpace I (M := M)
  let := boundarylessInterior_isManifold I (M := M)
  refine ⟨fun h => (boundarylessInterior_contMDiff_inclusion I).comp h, ?_⟩
  intro h x
  let p := g x
  let c := interiorChart I p
  have hs : ContMDiffAt J 𝓘(ℝ, E) ∞ (c ∘ g) x := by
    change ContMDiffAt J 𝓘(ℝ, E) ∞ ((extChartAt I p.1) ∘ (Subtype.val ∘ g)) x
    exact (contMDiffAt_extChartAt (I := I) (n := ∞) (x := p.1)).comp x (h x)
  have hp : p ∈ c.source := mem_interiorChart_source I p
  have hv := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hp))
  have hc : ContinuousAt g x :=
    Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr (h x).continuousAt
  apply (hv.comp x hs).congr_of_eventuallyEq
  filter_upwards [hc.eventually (c.open_source.eventually_mem hp)] with y hy
  exact (c.left_inv hy).symm

/-- The restricted extended chart on the ambient space underlying
a chart of the boundaryless interior. -/
def boundarylessInteriorAmbientChart (p : M) : OpenPartialHomeomorph M E :=
  interiorExtendedChart I (chartAt H p)

theorem mem_boundarylessInteriorAmbientChart_source_iff (p x : M) :
    x ∈ (boundarylessInteriorAmbientChart I p).source ↔
      x ∈ (extChartAt I p).source ∧ I.IsInteriorPoint x := by
  let c := extChartAt I p
  change (x ∈ c.source ∧ c x ∈ interior (range I)) ↔ _
  constructor
  · rintro ⟨hx, hy⟩
    have h := (chartAt H p).mem_interior_extend_target ((chartAt H p).map_source (by simpa [c] using hx)) hy
    exact ⟨hx, (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H p) (by simpa [c] using hx)).mpr h⟩
  · rintro ⟨hx, hi⟩
    have h := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H p) (by simpa [c] using hx)).mp hi
    exact ⟨hx, (chartAt H p).interior_extend_target_subset_interior_range h⟩

omit [IsManifold I ∞ M] in
theorem boundarylessInteriorAmbientChart_target (p : M) :
    (boundarylessInteriorAmbientChart I p).target = interior (extChartAt I p).target := by
  let c := extChartAt I p
  change (c.restr (c ⁻¹' interior (range I))).target = interior c.target
  rw [PartialEquiv.restr_target]
  have hTarget : interior c.target = c.target ∩ interior (range I) := by
    simp only [c, extChartAt_target, interior_inter,
      ((chartAt H p).open_target.preimage I.continuous_symm).interior_eq, inter_assoc,
      inter_eq_right.mpr interior_subset]
  rw [hTarget]
  ext z
  change z ∈ c.target ∧ c (c.symm z) ∈ interior (range I) ↔ _
  constructor <;> rintro ⟨hz, hz'⟩ <;> exact ⟨hz, by simpa only [c.right_inv hz] using hz'⟩

theorem boundarylessInteriorChart_source (x : manifoldInteriorOpen I (M := M)) :
    (interiorChart I x).source = Subtype.val ⁻¹' (boundarylessInteriorAmbientChart I x.val).source := by
  change univ ∩ _ = _
  exact univ_inter _

theorem boundarylessInteriorChart_target (x : manifoldInteriorOpen I (M := M)) :
    (interiorChart I x).target = (boundarylessInteriorAmbientChart I x.val).target := by
  let c := boundarylessInteriorAmbientChart I x.val
  apply le_antisymm
  · intro z hz
    exact hz.1
  · intro z hz
    have hSource : c.symm z ∈ c.source := c.map_target hz
    have hInt := ((mem_boundarylessInteriorAmbientChart_source_iff I x.val (c.symm z)).mp hSource).2
    refine ⟨hz, ?_⟩
    change c.symm z ∈ ((manifoldInteriorOpen I (M := M)).openPartialHomeomorphSubtypeCoe ⟨x⟩).target
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hInt

theorem boundarylessInteriorChart_symm_val
    (x : manifoldInteriorOpen I (M := M)) {z : E} (hz : z ∈ (interiorChart I x).target) :
    ((interiorChart I x).symm z).val = (extChartAt I x.val).symm z := by
  let j := (manifoldInteriorOpen I (M := M)).openPartialHomeomorphSubtypeCoe ⟨x⟩
  exact j.right_inv hz.2

/-- A compact set contained in the interior remains compact when
regarded inside the boundaryless manifold. -/
theorem isCompact_preimage_manifoldInterior {K : Set M}
    (hK : IsCompact K) (hInside : K ⊆ I.interior M) :
    IsCompact ((Subtype.val : manifoldInteriorOpen I (M := M) → M) ⁻¹' K) :=
  (manifoldInteriorOpen I (M := M)).2.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
    hK (by rwa [Subtype.range_coe])

end

end Uniruledness.AbelianCover
