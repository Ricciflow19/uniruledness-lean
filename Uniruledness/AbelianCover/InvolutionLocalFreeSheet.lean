import Uniruledness.AbelianCover.InvolutionOrbitCoordinateChart
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Smooth local quotient charts in the free part of an involution
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Function
open scoped ContDiff Manifold Topology

noncomputable section

variable {X H E : Type*} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
  (σ : X → X) (hσ : Involutive σ) (hCont : Continuous σ)

/-- A free local sheet is an open domain in an ordinary smooth chart,
disjoint from the involution translate. -/
structure InvolutionLocalFreeSheet where
  domain : Opens X
  ambientChart : OpenPartialHomeomorph X H
  subset_chart : (domain : Set X) ⊆ ambientChart.source
  disjoint : Disjoint (domain : Set X) (σ ⁻¹' (domain : Set X))
  maximalAtlas : ambientChart ∈ IsManifold.maximalAtlas I ∞ X
  center : domain

include hCont in
/-- Such a smooth local sheet exists through any nonfixed point, even if
the involution has other fixed points elsewhere. -/
theorem involutionLocalFreeSheet_exists (x : X) (hx : σ x ≠ x) :
    ∃ A : InvolutionLocalFreeSheet I σ, A.center.val = x := by
  obtain ⟨U, hU, hX, hD⟩ := involution_exists_disjoint_open σ hCont x hx
  let c := chartAt H x
  let S : Opens X := ⟨U ∩ c.source, hU.inter c.open_source⟩
  exact ⟨⟨S, c, inter_subset_right, hD.mono inter_subset_left (preimage_mono inter_subset_left),
    IsManifold.chart_mem_maximalAtlas x, ⟨x, hX, mem_chart_source H x⟩⟩, rfl⟩

private abbrev Q := InvolutionOrbitSpace σ hσ
private abbrev q := involutionOrbitMap σ hσ

/-- The open ambient chart coordinates of a free sheet identify exactly its
orbit equivalence and therefore induce ordinary quotient coordinates. -/
def InvolutionLocalFreeSheet.coordinateData (A : InvolutionLocalFreeSheet I σ) :
    InvolutionOrbitCoordinateData (V := H) σ hσ := by
  let f (x : A.domain) := A.ambientChart x.val
  have hF : Continuous f := continuousOn_univ.mp (A.ambientChart.continuousOn.comp
    continuous_subtype_val.continuousOn (fun p _ => A.subset_chart p.property))
  refine
    { domain := A.domain
      coordinates := f
      continuous := hF
      isOpenMap := ?_
      fibers := ?_ }
  · intro S hS
    have hOpen : IsOpen ((Subtype.val : A.domain → X) '' S) :=
      A.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap S hS
    have hSub : (Subtype.val : A.domain → X) '' S ⊆ A.ambientChart.source := by
      rintro _ ⟨x, _, rfl⟩
      exact A.subset_chart x.property
    have he : f '' S = A.ambientChart '' ((Subtype.val : A.domain → X) '' S) := by
      rw [image_image]
    rw [he]
    exact A.ambientChart.isOpen_image_of_subset_source hOpen hSub
  · intro x y
    constructor
    · intro h
      have h' : x.val = y.val := A.ambientChart.injOn (A.subset_chart x.property) (A.subset_chart y.property) h
      exact congrArg (q σ hσ) h'
    · intro h
      rcases (involutionOrbitMap_eq_iff σ hσ x.val y.val).mp h with h | h
      · exact congrArg A.ambientChart h.symm
      · have h' : σ x.val ∈ A.domain := h ▸ y.property
        exact (Set.disjoint_left.mp A.disjoint x.property h').elim

/-- The actual local free-sheet chart in the full orbit space. -/
def InvolutionLocalFreeSheet.chart (A : InvolutionLocalFreeSheet I σ) : OpenPartialHomeomorph (Q σ hσ) H :=
  (A.coordinateData I σ hσ).chart σ hσ hCont A.center

theorem InvolutionLocalFreeSheet.chart_source (A : InvolutionLocalFreeSheet I σ) :
    (A.chart I σ hσ hCont).source = q σ hσ '' A.domain :=
  (A.coordinateData I σ hσ).chart_source σ hσ hCont A.center

theorem InvolutionLocalFreeSheet.chart_apply (A : InvolutionLocalFreeSheet I σ) (p : X)
    (hp : p ∈ A.domain) : A.chart I σ hσ hCont (q σ hσ p) = A.ambientChart p :=
  (A.coordinateData I σ hσ).chart_apply σ hσ hCont A.center ⟨p, hp⟩

/-- On its target, the inverse quotient chart is represented by the original
ambient chart's inverse in the chosen free sheet. -/
theorem InvolutionLocalFreeSheet.chart_inverse (A : InvolutionLocalFreeSheet I σ) (z : H)
    (hz : z ∈ (A.chart I σ hσ hCont).target) :
    z ∈ A.ambientChart.target ∧ A.ambientChart.symm z ∈ A.domain ∧
      (A.chart I σ hσ hCont).symm z = q σ hσ (A.ambientChart.symm z) := by
  have hT : z ∈ range (fun p : A.domain => A.ambientChart p.val) :=
    (A.coordinateData I σ hσ).chart_target σ hσ hCont A.center ▸ hz
  obtain ⟨p, hp⟩ := hT
  have hS := A.subset_chart p.property
  have hZ : z ∈ A.ambientChart.target := hp ▸ A.ambientChart.map_source hS
  have hBack : A.ambientChart.symm z = p.val := by rw [← hp, A.ambientChart.left_inv hS]
  refine ⟨hZ, hBack.symm ▸ p.property, ?_⟩
  let c := A.chart I σ hσ hCont
  have hQ : q σ hσ p.val ∈ c.source := by
    rw [A.chart_source I σ hσ hCont]
    exact mem_image_of_mem _ p.property
  have he : c (q σ hσ p.val) = z := (A.chart_apply I σ hσ hCont p.val p.property).trans hp
  rw [hBack, ← he, c.left_inv hQ]

set_option maxHeartbeats 12000000 in
/-- Any two local free-sheet charts have smooth overlaps even when their
underlying involution also has fixed points elsewhere. -/
theorem InvolutionLocalFreeSheet.chart_transition_contDiffOn (A B : InvolutionLocalFreeSheet I σ)
    (hSmooth : ContMDiff I I ∞ σ) :
    ContDiffOn ℝ ∞ (I ∘ (A.chart I σ hσ hCont).symm.trans (B.chart I σ hσ hCont) ∘ I.symm)
      (I.symm ⁻¹' ((A.chart I σ hσ hCont).symm.trans (B.chart I σ hσ hCont)).source ∩ range I) := by
  let c := A.chart I σ hσ hCont
  let d := B.chart I σ hσ hCont
  let cx := A.ambientChart
  let cy := B.ambientChart
  intro w hw
  let z := I.symm w
  have hz : z ∈ (c.symm.trans d).source := hw.1
  have hwI : w ∈ range I := hw.2
  let u := cx.symm z
  let v := cy.symm (d (c.symm z))
  obtain ⟨hzCX, hu, hQu⟩ := A.chart_inverse I σ hσ hCont z hz.1
  have hDtarget : d (c.symm z) ∈ d.target := d.map_source hz.2
  obtain ⟨_, hv, hQv⟩ := B.chart_inverse I σ hσ hCont (d (c.symm z)) hDtarget
  have hOrbit : q σ hσ u = q σ hσ v := hQu.symm.trans ((d.left_inv hz.2).symm.trans hQv)
  obtain ⟨g, hgCont, hgSmooth, hgOrbit, hgPoint⟩ : ∃ g : X → X,
      Continuous g ∧ ContMDiff I I ∞ g ∧ (∀ r, q σ hσ (g r) = q σ hσ r) ∧ g u = v := by
    rcases (involutionOrbitMap_eq_iff σ hσ u v).mp hOrbit with h | h
    · exact ⟨id, continuous_id, contMDiff_id, fun _ => rfl, h.symm⟩
    · exact ⟨σ, hCont, hSmooth, involutionOrbitMap_involution σ hσ, h.symm⟩
  have hU : u ∈ cx.source := A.subset_chart hu
  have hV : g u ∈ cy.source := hgPoint.symm ▸ (B.subset_chart hv)
  have hDiff := ((contMDiffAt_iff_of_mem_maximalAtlas A.maximalAtlas B.maximalAtlas hU hV).mp (hgSmooth u)).2
  have hCenter : cx.extend I u = w := by
    change I (cx (cx.symm z)) = w
    rw [cx.right_inv hzCX]
    exact I.right_inv hwI
  rw [hCenter] at hDiff
  have hNear : (fun w : E => I (d (c.symm (I.symm w)))) =ᶠ[𝓝 w]
      (↑(cy.extend I) ∘ g ∘ ↑(cx.extend I).symm) := by
    have hOpen : ∀ᶠ w' in 𝓝 w, I.symm w' ∈ c.target :=
      I.continuous_symm.continuousAt.eventually (c.open_target.eventually_mem hz.1)
    have hC : ContinuousAt (fun w' => g (cx.symm (I.symm w'))) w :=
      hgCont.continuousAt.comp ((cx.symm.continuousAt hzCX).comp I.continuous_symm.continuousAt)
    have hW : g u ∈ B.domain := hgPoint.symm ▸ hv
    have hNearW := hC.eventually (B.domain.isOpen.eventually_mem hW)
    filter_upwards [hOpen, hNearW] with w' hw' hW'
    have hQ := (A.chart_inverse I σ hσ hCont (I.symm w') hw').2.2
    change g (cx.symm (I.symm w')) ∈ B.domain at hW'
    change I (d (c.symm (I.symm w'))) = I (cy (g (cx.symm (I.symm w'))))
    rw [hQ, ← hgOrbit (cx.symm (I.symm w')), B.chart_apply I σ hσ hCont _ hW']
  have hSub : I.symm ⁻¹' (c.symm.trans d).source ∩ range I ⊆ range I := inter_subset_right
  exact (hDiff.mono hSub).congr_of_eventuallyEq (hNear.filter_mono nhdsWithin_le_nhds) hNear.self_of_nhds

end

end Uniruledness.AbelianCover
