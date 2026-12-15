import Uniruledness.AbelianCover.OpenOverlapGluing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Smooth manifold gluing along a smooth open overlap. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] [ChartedSpace E N]

private def openOverlapAtlas (e : OpenPartialHomeomorph M N) : Set (OpenPartialHomeomorph (OpenOverlapGlue e) E) :=
  {c | (∃ d ∈ atlas E M, c = d.lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)) ∨
       ∃ d ∈ atlas E N, c = d.lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e)}

omit [NormedSpace ℝ E] in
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

omit [NormedSpace ℝ E] in
/-- Each preferred chart on the gluing is a preferred chart of one
of the two pieces transported through its inclusion. -/
theorem openOverlapChartAt_from_piece (e : OpenPartialHomeomorph M N) (z : OpenOverlapGlue e) :
    letI := openOverlapChartedSpace (E := E) e
    (∃ x : M, openOverlapGlueInl e x = z ∧
      chartAt E z = (chartAt E x).lift_openEmbedding (openOverlapGlueInl_isOpenEmbedding e)) ∨
      ∃ x : N, openOverlapGlueInr e x = z ∧
        chartAt E z = (chartAt E x).lift_openEmbedding (openOverlapGlueInr_isOpenEmbedding e) :=
  (openOverlapAtlas_cover (E := E) e z).choose_spec.2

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

private theorem liftedCharts_cross_transition_contDiffOn {P : Type*} [TopologicalSpace P] {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, E) n N]
    (f : M → P) (g : N → P) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (e : OpenPartialHomeomorph M N) (hEq : ∀ x y, f x = g y ↔ x ∈ e.source ∧ e x = y)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e e.source)
    (c : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph N E) (hc : c ∈ atlas E M) (hd : d ∈ atlas E N) :
    let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)
    ContDiffOn ℝ n T T.source := by
  let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg)
  obtain ⟨hSrc, hFun⟩ := liftedCharts_cross_transition f g hf hg e hEq c d
  have hc' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas ((contDiffGroupoid n 𝓘(ℝ, E)).subset_maximalAtlas hc)
  have hd' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n d d.source :=
    contMDiffOn_of_mem_maximalAtlas ((contDiffGroupoid n 𝓘(ℝ, E)).subset_maximalAtlas hd)
  let S := {x | x ∈ c.target ∧ c.symm x ∈ e.source ∧ e (c.symm x) ∈ d.source}
  have hS (x : E) (hx : x ∈ T.source) : x ∈ S := by
    change x ∈ {x | x ∈ c.target ∧ c.symm x ∈ e.source ∧ e (c.symm x) ∈ d.source}
    rw [← hSrc]
    exact hx
  have hTrans := hd'.comp
    (he.comp (hc'.mono (fun x hx => (hS x hx).1)) (fun x hx => (hS x hx).2.1))
    (fun x hx => (hS x hx).2.2)
  exact (contMDiffOn_iff_contDiffOn.mp hTrans).congr hFun

private theorem samePiece_transition_contDiffOn {P : Type*} [TopologicalSpace P] {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] (f : M → P) (hf : IsOpenEmbedding f)
    (c d : OpenPartialHomeomorph M E) (hc : c ∈ atlas E M) (hd : d ∈ atlas E M) :
    let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hf)
    ContDiffOn ℝ n T T.source := by
  let T := (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hf)
  change ContDiffOn ℝ n T T.source
  rw [show T = c.symm.trans d from OpenPartialHomeomorph.lift_openEmbedding_trans c d hf]
  have h := StructureGroupoid.compatible (contDiffGroupoid n 𝓘(ℝ, E)) hc hd
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id, preimage_id, range_id, inter_univ] using h.1

/-- Gluing along a smooth open overlap yields a smooth manifold
structure whose atlas consists of the transported charts. -/
theorem openOverlapGlue_isManifold (e : OpenPartialHomeomorph M N) {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, E) n N]
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm e.target) :
    letI := openOverlapChartedSpace (E := E) e
    IsManifold 𝓘(ℝ, E) n (OpenOverlapGlue e) := by
  letI := openOverlapChartedSpace (E := E) e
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
  have h : ContDiffOn ℝ n (c.symm.trans d) (c.symm.trans d).source := by
    rcases hc' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
      rcases hd' with ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩
    · exact samePiece_transition_contDiffOn f hf c' d' hc' hd'
    · exact liftedCharts_cross_transition_contDiffOn f g hf hg e hEq he c' d' hc' hd'
    · exact liftedCharts_cross_transition_contDiffOn g f hg hf e.symm hEq' he' c' d' hc' hd'
    · exact samePiece_transition_contDiffOn g hg c' d' hc' hd'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id, preimage_id, range_id, inter_univ] using h

/-- An open embedding is smooth when the target atlas contains its
transported charts. -/
theorem contMDiff_of_lifted_charts {P : Type*} [TopologicalSpace P] [ChartedSpace E P] {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, E) n P] {f : M → P} (hf : IsOpenEmbedding f)
    (hAtlas : ∀ c ∈ atlas E M, c.lift_openEmbedding hf ∈ atlas E P) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n f := by
  intro x
  let c := chartAt E x
  let d := c.lift_openEmbedding hf
  have hx : x ∈ c.source := mem_chart_source E x
  have hcx : c x ∈ d.target := c.map_source hx
  have hd : d ∈ (contDiffGroupoid n 𝓘(ℝ, E)).maximalAtlas P :=
    (contDiffGroupoid n 𝓘(ℝ, E)).subset_maximalAtlas (hAtlas c (chart_mem_atlas E x))
  have hInv := (contMDiffOn_symm_of_mem_maximalAtlas hd _ hcx).contMDiffAt (d.open_target.mem_nhds hcx)
  have hChart := (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := n) (x := x) x hx).contMDiffAt
    (c.open_source.mem_nhds hx)
  apply (hInv.comp x hChart).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hx] with y hy
  change f y = f (c.symm (c y))
  rw [c.left_inv hy]

/-- Both canonical inclusions into the smooth overlap gluing are
smooth open embeddings. -/
theorem openOverlapGlue_contMDiff_inclusions (e : OpenPartialHomeomorph M N) {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] [IsManifold 𝓘(ℝ, E) n N]
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm e.target) :
    letI := openOverlapChartedSpace (E := E) e
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (openOverlapGlueInl e) ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (openOverlapGlueInr e) := by
  letI := openOverlapChartedSpace (E := E) e
  letI := openOverlapGlue_isManifold e he he'
  exact ⟨contMDiff_of_lifted_charts (openOverlapGlueInl_isOpenEmbedding e)
      (fun c hc => Or.inl ⟨c, hc, rfl⟩),
    contMDiff_of_lifted_charts (openOverlapGlueInr_isOpenEmbedding e)
      (fun c hc => Or.inr ⟨c, hc, rfl⟩)⟩

end

end Uniruledness.AbelianCover
