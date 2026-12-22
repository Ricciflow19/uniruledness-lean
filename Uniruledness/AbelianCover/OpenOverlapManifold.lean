import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Uniruledness.AbelianCover.OpenOverlapGluing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Uniruledness.AbelianCover.PositiveJacobianAtlas

/-! Smooth manifold gluing along a smooth open overlap. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
variable {E : Type*} [TopologicalSpace E] [Nonempty E] [ChartedSpace E M] [ChartedSpace E N]

private def openOverlapAtlas (e : OpenPartialHomeomorph M N) : Set (OpenPartialHomeomorph (OpenOverlapGlue e) E) :=
  {c | (∃ d ∈ atlas E M, c = d.lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)) ∨
       ∃ d ∈ atlas E N, c = d.lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)}

private theorem openOverlapAtlas_cover (e : OpenPartialHomeomorph M N) (z : OpenOverlapGlue e) :
    ∃ c : OpenPartialHomeomorph (OpenOverlapGlue e) E, z ∈ c.source ∧
      ((∃ x : M, openOverlapGlueInl e x = z ∧
        c = (chartAt E x).lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)) ∨
        ∃ x : N, openOverlapGlueInr e x = z ∧
          c = (chartAt E x).lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)) := by
  rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · let c := chartAt E x
    let h := openOverlapGlueInl_isOpenEmbedding e
    exact ⟨c.lift_openEmbedding h, mem_image_of_mem _ (mem_chart_source E x), Or.inl ⟨x, rfl, rfl⟩⟩
  · let c := chartAt E x
    let h := openOverlapGlueInr_isOpenEmbedding e
    exact ⟨c.lift_openEmbedding h, mem_image_of_mem _ (mem_chart_source E x), Or.inr ⟨x, rfl, rfl⟩⟩

/-- The glued space has the atlas obtained by transporting the charts
of its two pieces through the canonical open embeddings. -/
@[instance_reducible]
def openOverlapChartedSpace (e : OpenPartialHomeomorph M N) : ChartedSpace E (OpenOverlapGlue e) where
  atlas := openOverlapAtlas (E := E) e
  chartAt z := (openOverlapAtlas_cover (E := E) e z).choose
  mem_chart_source z := (openOverlapAtlas_cover (E := E) e z).choose_spec.1
  chart_mem_atlas z := by
    rcases (openOverlapAtlas_cover (E := E) e z).choose_spec.2 with ⟨x, _, hc⟩ | ⟨x, _, hc⟩
    · exact Or.inl ⟨chartAt E x, chart_mem_atlas E x, hc⟩
    · exact Or.inr ⟨chartAt E x, chart_mem_atlas E x, hc⟩

/-- Each preferred chart on the gluing is a preferred chart of one
of the two pieces transported through its inclusion. -/
theorem openOverlapChartAt_from_piece (e : OpenPartialHomeomorph M N) (z : OpenOverlapGlue e) :
    letI := openOverlapChartedSpace (E := E) e
    (∃ x : M, openOverlapGlueInl e x = z ∧
      chartAt E z = (chartAt E x).lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)) ∨
      ∃ x : N, openOverlapGlueInr e x = z ∧
        chartAt E z = (chartAt E x).lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e) :=
  (openOverlapAtlas_cover (E := E) e z).choose_spec.2

omit [ChartedSpace E M] [ChartedSpace E N] in
private theorem liftedCharts_cross_transition {P : Type*} [TopologicalSpace P]
    (f : M → P) (g : N → P) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (e : OpenPartialHomeomorph M N) (hEq : ∀ x y, f x = g y ↔ x ∈ e.source ∧ e x = y)
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E) :
    let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)
    T.source = {x | x ∈ c.target ∧ c.symm x ∈ e.source ∧ e (c.symm x) ∈ d.source} ∧
      EqOn T (d ∘ e ∘ c.symm) T.source := by
  let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)
  have hSrc : T.source = {x | x ∈ c.target ∧ c.symm x ∈ e.source ∧ e (c.symm x) ∈ d.source} := by
    ext x
    change (x ∈ c.target ∧ f (c.symm x) ∈ g '' d.source) ↔
      (x ∈ c.target ∧ c.symm x ∈ e.source ∧ e (c.symm x) ∈ d.source)
    constructor
    · rintro ⟨hx, y, hy, heq⟩
      obtain ⟨hsrc, rfl⟩ := (hEq (c.symm x) y).mp heq.symm
      exact ⟨hx, hsrc, hy⟩
    · rintro ⟨hx, hsrc, hd⟩
      exact ⟨hx, e (c.symm x), hd, ((hEq _ _).mpr ⟨hsrc, rfl⟩).symm⟩
  refine ⟨hSrc, ?_⟩
  intro x hx
  have hMem : x ∈ {x | x ∈ c.target ∧ c.symm x ∈ e.source ∧ e (c.symm x) ∈ d.source} := hSrc ▸ hx
  have hSrc' : c.symm x ∈ e.source := hMem.2.1
  change (d.lift_openEmbedding hg) (f (c.symm x)) = d (e (c.symm x))
  rw [(hEq _ _).mpr ⟨hSrc', rfl⟩, d.lift_openEmbedding_apply]

private theorem liftedCharts_cross_transition_contDiffOn {F P : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] {n : ℕ∞ω}
    (I : ModelWithCorners ℝ F E) [IsManifold I n M] [IsManifold I n N]
    (f : M → P) (g : N → P) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (e : OpenPartialHomeomorph M N) (hEq : ∀ x y, f x = g y ↔ x ∈ e.source ∧ e x = y)
    (he : ContMDiffOn I I n e e.source)
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E)
    (hc : c ∈ atlas E M) (hd : d ∈ atlas E N) :
    let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)
    ContDiffOn ℝ n (I ∘ T ∘ I.symm) (I.symm ⁻¹' T.source ∩ range I) := by
  let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)
  obtain ⟨hSrc, hFun⟩ := liftedCharts_cross_transition f g hf hg e hEq c d
  let S := {x | x ∈ c.source ∧ x ∈ e.source ∧ e x ∈ d.source}
  have hSmooth := (contMDiffOn_iff_of_mem_maximalAtlas'
      ((contDiffGroupoid n I).subset_maximalAtlas hc) ((contDiffGroupoid n I).subset_maximalAtlas hd)
      (show S ⊆ c.source from fun _ hx => hx.1)
      (show MapsTo e S d.source from fun _ hx => hx.2.2)).mp
    (he.mono (show S ⊆ e.source from fun _ hx => hx.2.1))
  have hSub : I.symm ⁻¹' T.source ∩ range I ⊆ (c.extend I) '' S := by
    rintro _ ⟨hz, y, rfl⟩
    have hY : y ∈ T.source := by
      change I.symm (I y) ∈ T.source at hz
      rwa [I.left_inv y] at hz
    have hy : y ∈ {x | x ∈ c.target ∧ c.symm x ∈ e.source ∧ e (c.symm x) ∈ d.source} := by
      rw [← hSrc]
      exact hY
    exact ⟨c.symm y, ⟨c.map_target hy.1, hy.2.1, hy.2.2⟩, congrArg I (c.right_inv hy.1)⟩
  refine (hSmooth.mono hSub).congr ?_
  intro x hx
  change I (T (I.symm x)) = I (d (e (c.symm (I.symm x))))
  exact congrArg I (hFun hx.1)

private theorem samePiece_transition_contDiffOn {F P : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] {n : ℕ∞ω}
    (I : ModelWithCorners ℝ F E) [IsManifold I n M] (f : M → P) (hf : IsOpenEmbedding f)
    (c d : OpenPartialHomeomorph M E) (hc : c ∈ atlas E M) (hd : d ∈ atlas E M) :
    let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hf)
    ContDiffOn ℝ n (I ∘ T ∘ I.symm) (I.symm ⁻¹' T.source ∩ range I) := by
  let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hf)
  change ContDiffOn ℝ n (I ∘ T ∘ I.symm) (I.symm ⁻¹' T.source ∩ range I)
  rw [show T = c.symm.trans d from OpenPartialHomeomorph.lift_openEmbedding_trans c d hf]
  have h := StructureGroupoid.compatible (contDiffGroupoid n I) hc hd
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
  exact h.1

/-- Gluing along a smooth open overlap preserves a common model
with corners. -/
theorem openOverlapGlue_isManifold_withCorners {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ModelWithCorners ℝ F E) (e : OpenPartialHomeomorph M N) {n : ℕ∞ω}
    [IsManifold I n M] [IsManifold I n N]
    (he : ContMDiffOn I I n e e.source) (he' : ContMDiffOn I I n e.symm e.target) :
    letI := openOverlapChartedSpace (E := E) e
    IsManifold I n (OpenOverlapGlue e) := by
  let := openOverlapChartedSpace (E := E) e
  let f := openOverlapGlueInl e
  let g := openOverlapGlueInr e
  let hf := openOverlapGlueInl_isOpenEmbedding e
  let hg := openOverlapGlueInr_isOpenEmbedding e
  have hEq (x : M) (y : N) : f x = g y ↔ x ∈ e.source ∧ e x = y := openOverlapGlueInl_eq_inr_iff e x y
  have hEq' (y : N) (x : M) : g y = f x ↔ y ∈ e.target ∧ e.symm y = x := by
    constructor
    · intro h
      obtain ⟨hx, rfl⟩ := (hEq x y).mp h.symm
      exact ⟨e.map_source hx, e.left_inv hx⟩
    · rintro ⟨hy, rfl⟩
      exact ((hEq (e.symm y) y).mpr ⟨e.map_target hy, e.right_inv hy⟩).symm
  apply isManifold_of_contDiffOn
  intro c d hc hd
  have hc' : c ∈ openOverlapAtlas (E := E) e := hc
  have hd' : d ∈ openOverlapAtlas (E := E) e := hd
  rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
    rcases hd' with ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩
  · exact samePiece_transition_contDiffOn I f hf c' d' hc' hd'
  · exact liftedCharts_cross_transition_contDiffOn I f g hf hg e hEq he c' d' hc' hd'
  · exact liftedCharts_cross_transition_contDiffOn I g f hg hf e.symm hEq' he' c' d' hc' hd'
  · exact samePiece_transition_contDiffOn I g hg c' d' hc' hd'

omit [ChartedSpace E M] [ChartedSpace E N] in
/-- In overlap coordinates the determinant of a mixed transition is
the determinant of the gluing map expressed in the two original charts. -/
private theorem liftedCharts_cross_transition_fderivWithin {F P : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
    (I : ModelWithCorners ℝ F E)
    (f : M → P) (g : N → P) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (e : OpenPartialHomeomorph M N) (hEq : ∀ x y, f x = g y ↔ x ∈ e.source ∧ e x = y)
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E) {x : F}
    (hx : x ∈ I.symm ⁻¹' ((c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)).source ∩ range I) :
    (I.symm x ∈ c.target ∧ c.symm (I.symm x) ∈ e.source ∧ e (c.symm (I.symm x)) ∈ d.source) ∧
      fderivWithin ℝ (I ∘ ((c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)) ∘ I.symm)
        (range I) x = fderivWithin ℝ (I ∘ d ∘ e ∘ c.symm ∘ I.symm) (range I) x := by
  let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)
  obtain ⟨hSrc, hFun⟩ := liftedCharts_cross_transition f g hf hg e hEq c d
  have hxSrc : I.symm x ∈ T.source := hx.1
  have hNear : I.symm ⁻¹' T.source ∈ 𝓝[range I] x :=
    I.continuousOn_symm x hx.2 ((T.open_source).mem_nhds hxSrc)
  have hEv : (I ∘ T ∘ I.symm) =ᶠ[𝓝[range I] x] (I ∘ d ∘ e ∘ c.symm ∘ I.symm) :=
    Filter.mem_of_superset hNear (fun y hy => congrArg I (hFun hy))
  have hCoord : I.symm x ∈ {y | y ∈ c.target ∧ c.symm y ∈ e.source ∧ e (c.symm y) ∈ d.source} := by
    rw [← hSrc]
    exact hxSrc
  exact ⟨hCoord, hEv.fderivWithin_eq (congrArg I (hFun hxSrc))⟩

/-- The two oriented atlases glue when the coordinate expressions
of the overlap preserve orientation in both directions. This also
applies to a model with boundary, using derivatives within its range. -/
theorem positiveJacobianAtlas_openOverlapGlue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ModelWithCorners ℝ F E) (e : OpenPartialHomeomorph M N)
    (hM : PositiveJacobianAtlas I M) (hN : PositiveJacobianAtlas I N)
    (hMN : ∀ c ∈ atlas E M, ∀ d ∈ atlas E N, ∀ x ∈ range I,
      I.symm x ∈ c.target → c.symm (I.symm x) ∈ e.source → e (c.symm (I.symm x)) ∈ d.source →
      0 < (fderivWithin ℝ (I ∘ d ∘ e ∘ c.symm ∘ I.symm) (range I) x).toLinearMap.det)
    (hNM : ∀ c ∈ atlas E N, ∀ d ∈ atlas E M, ∀ x ∈ range I,
      I.symm x ∈ c.target → c.symm (I.symm x) ∈ e.target → e.symm (c.symm (I.symm x)) ∈ d.source →
      0 < (fderivWithin ℝ (I ∘ d ∘ e.symm ∘ c.symm ∘ I.symm) (range I) x).toLinearMap.det) :
    letI := openOverlapChartedSpace (E := E) e
    PositiveJacobianAtlas I (OpenOverlapGlue e) := by
  let := openOverlapChartedSpace (E := E) e
  let f := openOverlapGlueInl e
  let g := openOverlapGlueInr e
  let hf := openOverlapGlueInl_isOpenEmbedding e
  let hg := openOverlapGlueInr_isOpenEmbedding e
  have hEq (x : M) (y : N) : f x = g y ↔ x ∈ e.source ∧ e x = y :=
    openOverlapGlueInl_eq_inr_iff e x y
  have hEq' (y : N) (x : M) : g y = f x ↔ y ∈ e.target ∧ e.symm y = x := by
    constructor
    · intro h
      obtain ⟨hx, rfl⟩ := (hEq x y).mp h.symm
      exact ⟨e.map_source hx, e.left_inv hx⟩
    · rintro ⟨hy, rfl⟩
      exact ((hEq (e.symm y) y).mpr ⟨e.map_target hy, e.right_inv hy⟩).symm
  intro c hc d hd x hx
  change c ∈ openOverlapAtlas (E := E) e at hc
  change d ∈ openOverlapAtlas (E := E) e at hd
  rcases hc with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases hd with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · simp only [OpenPartialHomeomorph.lift_openEmbedding_trans] at hx ⊢
    exact hM c hc d hd x hx
  · obtain ⟨⟨h₁, h₂, h₃⟩, h⟩ := liftedCharts_cross_transition_fderivWithin I f g hf hg e hEq c d hx
    rw [h]
    exact hMN c hc d hd x hx.2 h₁ h₂ h₃
  · obtain ⟨⟨h₁, h₂, h₃⟩, h⟩ := liftedCharts_cross_transition_fderivWithin I g f hg hf e.symm hEq' c d hx
    rw [h]
    exact hNM c hc d hd x hx.2 h₁ h₂ h₃
  · simp only [OpenPartialHomeomorph.lift_openEmbedding_trans] at hx ⊢
    exact hN c hc d hd x hx

/-- Gluing boundaryless manifolds along a smooth open overlap gives a
boundaryless manifold. -/
theorem openOverlapGlue_isManifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [ChartedSpace E N] (e : OpenPartialHomeomorph M N) {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, E) n N]
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm e.target) :
    letI := openOverlapChartedSpace (E := E) e
    IsManifold 𝓘(ℝ, E) n (OpenOverlapGlue e) :=
  openOverlapGlue_isManifold_withCorners 𝓘(ℝ, E) e he he'

/-- An open embedding is smooth when the target atlas contains its
transported charts. -/
theorem contMDiff_of_lifted_charts_withCorners {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] [ChartedSpace E P] {n : ℕ∞ω} (I : ModelWithCorners ℝ F E)
    [IsManifold I n M] [IsManifold I n P] {f : M → P} (hf : IsOpenEmbedding f)
    (hAtlas : ∀ c ∈ atlas E M, c.lift_openEmbedding hf ∈ atlas E P) :
    ContMDiff I I n f := by
  intro x
  let c := chartAt E x
  let d := c.lift_openEmbedding hf
  have hx : x ∈ c.source := mem_chart_source E x
  have hcx : c x ∈ d.target := c.map_source hx
  have hd : d ∈ (contDiffGroupoid n I).maximalAtlas P :=
    (contDiffGroupoid n I).subset_maximalAtlas (hAtlas c (chart_mem_atlas E x))
  have hInv := (contMDiffOn_symm_of_mem_maximalAtlas hd _ hcx).contMDiffAt (d.open_target.mem_nhds hcx)
  have hChart := (contMDiffOn_chart (I := I) (n := n) (x := x) x hx).contMDiffAt
    (c.open_source.mem_nhds hx)
  apply (hInv.comp x hChart).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hx] with y hy
  change f y = f (c.symm (c y))
  rw [c.left_inv hy]

/-- An open embedding that transports source charts into the target
atlas is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_lifted_charts_withCorners {F P : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace E P]
    (I : ModelWithCorners ℝ F E) [IsManifold I ∞ M] [IsManifold I ∞ P]
    {f : M → P} (hf : IsOpenEmbedding f)
    (hAtlas : ∀ c ∈ atlas E M, c.lift_openEmbedding hf ∈ atlas E P) :
    IsLocalDiffeomorph I I ∞ f := by
  intro x
  let c := chartAt E x
  let d := c.lift_openEmbedding hf
  have hd : d ∈ (contDiffGroupoid ∞ I).maximalAtlas P :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas (hAtlas c (chart_mem_atlas E x))
  let C : PartialDiffeomorph I I M E ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  let D : PartialDiffeomorph I I P E ∞ :=
    { toPartialEquiv := d.toPartialEquiv
      open_source := d.open_source
      open_target := d.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hd
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hd }
  have hx : x ∈ c.source := mem_chart_source E x
  refine ⟨C.trans D.symm, ⟨hx, c.map_source hx⟩, ?_⟩
  intro y hy
  have hy₁ : y ∈ c.source := hy.1
  change f y = f (c.symm (c y))
  rw [c.left_inv hy₁]

/-- An open embedding between real-coordinate manifolds is smooth
when the target atlas contains its transported charts. -/
theorem contMDiff_of_lifted_charts {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E M] [ChartedSpace E P] {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, E) n P] {f : M → P} (hf : IsOpenEmbedding f)
    (hAtlas : ∀ c ∈ atlas E M, c.lift_openEmbedding hf ∈ atlas E P) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n f :=
  contMDiff_of_lifted_charts_withCorners 𝓘(ℝ, E) hf hAtlas

/-- Both canonical inclusions into the smooth overlap gluing are
smooth open embeddings. -/
theorem openOverlapGlue_contMDiff_inclusions_withCorners {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ModelWithCorners ℝ F E) (e : OpenPartialHomeomorph M N) {n : ℕ∞ω}
    [IsManifold I n M] [IsManifold I n N]
    (he : ContMDiffOn I I n e e.source)
    (he' : ContMDiffOn I I n e.symm e.target) :
    letI := openOverlapChartedSpace (E := E) e
    ContMDiff I I n (openOverlapGlueInl e) ∧
    ContMDiff I I n (openOverlapGlueInr e) := by
  let := openOverlapChartedSpace (E := E) e
  let := openOverlapGlue_isManifold_withCorners I e he he'
  exact ⟨contMDiff_of_lifted_charts_withCorners I (openOverlapGlueInl_isOpenEmbedding e)
      (fun c hc => Or.inl ⟨c, hc, rfl⟩),
    contMDiff_of_lifted_charts_withCorners I (openOverlapGlueInr_isOpenEmbedding e)
      (fun c hc => Or.inr ⟨c, hc, rfl⟩)⟩


/-- Both inclusions into a boundaryless gluing are smooth. -/
theorem openOverlapGlue_contMDiff_inclusions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [ChartedSpace E N] (e : OpenPartialHomeomorph M N) {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, E) n N]
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm e.target) :
    letI := openOverlapChartedSpace (E := E) e
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (openOverlapGlueInl e) ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (openOverlapGlueInr e) :=
  openOverlapGlue_contMDiff_inclusions_withCorners 𝓘(ℝ, E) e he he'

end

end Uniruledness.AbelianCover
