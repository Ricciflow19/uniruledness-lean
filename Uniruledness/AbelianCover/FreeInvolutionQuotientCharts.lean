import Uniruledness.AbelianCover.InvolutionQuotientTopology
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Quotient charts from open sheets of a free involution
-/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

variable {X H : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace H] [ChartedSpace H X]
  (σ : X → X) (hσ : Involutive σ) (hCont : Continuous σ) (hFree : ∀ x, σ x ≠ x)

private abbrev Q := InvolutionOrbitSpace σ hσ
private abbrev q := involutionOrbitMap σ hσ

private def sheetOpen (x : X) : Opens X :=
  let h := involution_exists_disjoint_open σ hCont x (hFree x)
  ⟨h.choose ∩ (chartAt H x).source, h.choose_spec.1.inter (chartAt H x).open_source⟩

private theorem sheetOpen_mem (x : X) : x ∈ sheetOpen (H := H) σ hCont hFree x :=
  ⟨(involution_exists_disjoint_open σ hCont x (hFree x)).choose_spec.2.1, mem_chart_source H x⟩

private theorem sheetOpen_subset_chart (x : X) :
    (sheetOpen (H := H) σ hCont hFree x : Set X) ⊆ (chartAt H x).source := inter_subset_right

private theorem sheetOpen_disjoint (x : X) :
    Disjoint (sheetOpen (H := H) σ hCont hFree x : Set X) (σ ⁻¹' (sheetOpen (H := H) σ hCont hFree x : Set X)) := by
  let U := (involution_exists_disjoint_open σ hCont x (hFree x)).choose
  have h := (involution_exists_disjoint_open σ hCont x (hFree x)).choose_spec.2.2
  exact h.mono inter_subset_left (preimage_mono inter_subset_left)

private theorem sheetProjection_openEmbedding (x : X) :
    IsOpenEmbedding (fun p : sheetOpen (H := H) σ hCont hFree x => q σ hσ p.val) :=
  involutionOrbitMap_openEmbedding_of_disjoint σ hσ hCont (sheetOpen (H := H) σ hCont hFree x : Set X)
    (sheetOpen (H := H) σ hCont hFree x).isOpen (sheetOpen_disjoint (H := H) σ hCont hFree x)

private def sheetProjection (x : X) : OpenPartialHomeomorph (sheetOpen (H := H) σ hCont hFree x) (Q σ hσ) := by
  letI : Nonempty (sheetOpen (H := H) σ hCont hFree x) := ⟨⟨x, sheetOpen_mem (H := H) σ hCont hFree x⟩⟩
  exact (sheetProjection_openEmbedding (H := H) σ hσ hCont hFree x).toOpenPartialHomeomorph _

private theorem sheetProjection_source (x : X) : (sheetProjection (H := H) σ hσ hCont hFree x).source = univ := by
  letI : Nonempty (sheetOpen (H := H) σ hCont hFree x) := ⟨⟨x, sheetOpen_mem (H := H) σ hCont hFree x⟩⟩
  exact (sheetProjection_openEmbedding (H := H) σ hσ hCont hFree x).toOpenPartialHomeomorph_source _

private theorem sheetProjection_target (x : X) :
    (sheetProjection (H := H) σ hσ hCont hFree x).target = range (fun p : sheetOpen (H := H) σ hCont hFree x => q σ hσ p.val) := by
  letI : Nonempty (sheetOpen (H := H) σ hCont hFree x) := ⟨⟨x, sheetOpen_mem (H := H) σ hCont hFree x⟩⟩
  exact (sheetProjection_openEmbedding (H := H) σ hσ hCont hFree x).toOpenPartialHomeomorph_target _

private def sheetCoordinates (x : X) : OpenPartialHomeomorph (sheetOpen (H := H) σ hCont hFree x) H :=
  ((sheetOpen (H := H) σ hCont hFree x).openPartialHomeomorphSubtypeCoe ⟨x, sheetOpen_mem (H := H) σ hCont hFree x⟩).trans
    (chartAt H x)

private theorem sheetCoordinates_source (x : X) : (sheetCoordinates (H := H) σ hCont hFree x).source = univ := by
  ext p
  constructor
  · intro _
    exact mem_univ _
  · intro _
    exact ⟨mem_univ _, sheetOpen_subset_chart (H := H) σ hCont hFree x p.property⟩

private theorem sheetCoordinates_inverse_coe (x : X) (z : H) (hz : z ∈ (sheetCoordinates (H := H) σ hCont hFree x).target) :
    ((sheetCoordinates (H := H) σ hCont hFree x).symm z).val = (chartAt H x).symm z := by
  let A := (sheetOpen (H := H) σ hCont hFree x).openPartialHomeomorphSubtypeCoe ⟨x, sheetOpen_mem (H := H) σ hCont hFree x⟩
  have h : (chartAt H x).symm z ∈ A.target := hz.2
  exact A.right_inv h

/-- Around any given lift of a quotient point, the original manifold coordinates descend to an ordinary open quotient chart. -/
def freeInvolutionOrbitChart (x : X) : OpenPartialHomeomorph (Q σ hσ) H :=
  (sheetProjection (H := H) σ hσ hCont hFree x).symm.trans (sheetCoordinates (H := H) σ hCont hFree x)

/-- The source of the quotient chart consists of the projected local sheet. -/
theorem freeInvolutionOrbitChart_source (x : X) :
    (freeInvolutionOrbitChart (H := H) σ hσ hCont hFree x).source = q σ hσ '' (sheetOpen (H := H) σ hCont hFree x : Set X) := by
  rw [freeInvolutionOrbitChart, OpenPartialHomeomorph.trans_source, sheetCoordinates_source, preimage_univ, inter_univ]
  rw [OpenPartialHomeomorph.symm_source, sheetProjection_target]
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val, p.property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

theorem freeInvolutionOrbitChart_center_mem (x : X) :
    q σ hσ x ∈ (freeInvolutionOrbitChart (H := H) σ hσ hCont hFree x).source := by
  rw [freeInvolutionOrbitChart_source]
  exact mem_image_of_mem _ (sheetOpen_mem (H := H) σ hCont hFree x)

private theorem freeInvolutionOrbitChart_forward (x y : X) (hy : y ∈ sheetOpen (H := H) σ hCont hFree x) :
    freeInvolutionOrbitChart (H := H) σ hσ hCont hFree x (q σ hσ y) = chartAt H x y := by
  let A := sheetProjection (H := H) σ hσ hCont hFree x
  let B := sheetCoordinates (H := H) σ hCont hFree x
  have h : (⟨y, hy⟩ : sheetOpen (H := H) σ hCont hFree x) ∈ A.source := by
    change (⟨y, hy⟩ : sheetOpen (H := H) σ hCont hFree x) ∈ (sheetProjection (H := H) σ hσ hCont hFree x).source
    rw [sheetProjection_source]
    exact mem_univ _
  change B (A.symm (A ⟨y, hy⟩)) = chartAt H x y
  rw [A.left_inv h]
  rfl

private theorem freeInvolutionOrbitChart_inverse_mem (x : X) (z : H)
    (hz : z ∈ (freeInvolutionOrbitChart (H := H) σ hσ hCont hFree x).target) :
    (chartAt H x).symm z ∈ sheetOpen (H := H) σ hCont hFree x := by
  have hz' : z ∈ (sheetCoordinates (H := H) σ hCont hFree x).target := hz.1
  rw [← sheetCoordinates_inverse_coe (H := H) σ hCont hFree x z hz']
  exact ((sheetCoordinates (H := H) σ hCont hFree x).symm z).property

/-- The inverse quotient chart is the orbit of the original inverse chart on its local domain. -/
theorem freeInvolutionOrbitChart_inverse (x : X) (z : H)
    (hz : z ∈ (freeInvolutionOrbitChart (H := H) σ hσ hCont hFree x).target) :
    (freeInvolutionOrbitChart (H := H) σ hσ hCont hFree x).symm z = q σ hσ ((chartAt H x).symm z) := by
  have hz' : z ∈ (sheetCoordinates (H := H) σ hCont hFree x).target := hz.1
  change q σ hσ ((sheetCoordinates (H := H) σ hCont hFree x).symm z).val = _
  rw [sheetCoordinates_inverse_coe (H := H) σ hCont hFree x z hz']

private theorem quotient_representative_exists (p : Q σ hσ) : ∃ x, q σ hσ x = p :=
  involutionOrbitMap_surjective σ hσ p

/-- The quotient of a free topological involution inherits an atlas on the same model space. -/
@[instance_reducible]
def freeInvolutionOrbitChartedSpace : ChartedSpace H (Q σ hσ) where
  atlas := range (freeInvolutionOrbitChart (H := H) σ hσ hCont hFree)
  chartAt p := freeInvolutionOrbitChart (H := H) σ hσ hCont hFree ((quotient_representative_exists σ hσ p).choose)
  mem_chart_source p := by
    let x := (quotient_representative_exists σ hσ p).choose
    have hx : q σ hσ x = p := (quotient_representative_exists σ hσ p).choose_spec
    change p ∈ (freeInvolutionOrbitChart (H := H) σ hσ hCont hFree x).source
    rw [← hx]
    exact freeInvolutionOrbitChart_center_mem (H := H) σ hσ hCont hFree x
  chart_mem_atlas p := mem_range_self _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
/-- The quotient atlas is smooth whenever the freely acting involution
is smooth. This applies to manifolds with boundary as well. -/
theorem freeInvolutionOrbit_isManifold (hSmooth : ContMDiff I I ∞ σ) :
    letI := freeInvolutionOrbitChartedSpace (H := H) σ hσ hCont hFree
    IsManifold I ∞ (Q σ hσ) := by
  let := freeInvolutionOrbitChartedSpace (H := H) σ hσ hCont hFree
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨x, rfl⟩ := hc
  obtain ⟨y, rfl⟩ := hd
  let c := freeInvolutionOrbitChart (H := H) σ hσ hCont hFree x
  let d := freeInvolutionOrbitChart (H := H) σ hσ hCont hFree y
  let cx := chartAt H x
  let cy := chartAt H y
  intro w hw
  let z := I.symm w
  have hz : z ∈ (c.symm.trans d).source := hw.1
  have hwI : w ∈ range I := hw.2
  let u := cx.symm z
  let v := cy.symm (d (c.symm z))
  have hu : u ∈ sheetOpen (H := H) σ hCont hFree x := freeInvolutionOrbitChart_inverse_mem (H := H) σ hσ hCont hFree x z hz.1
  have hDtarget : d (c.symm z) ∈ d.target := d.map_source hz.2
  have hv : v ∈ sheetOpen (H := H) σ hCont hFree y := freeInvolutionOrbitChart_inverse_mem (H := H) σ hσ hCont hFree y _ hDtarget
  have hQu : c.symm z = q σ hσ u := freeInvolutionOrbitChart_inverse (H := H) σ hσ hCont hFree x z hz.1
  have hQv : d.symm (d (c.symm z)) = q σ hσ v := freeInvolutionOrbitChart_inverse (H := H) σ hσ hCont hFree y _ hDtarget
  have hOrbit : q σ hσ u = q σ hσ v := hQu.symm.trans ((d.left_inv hz.2).symm.trans hQv)
  obtain ⟨g, hgCont, hgSmooth, hgOrbit, hgPoint⟩ : ∃ g : X → X,
      Continuous g ∧ ContMDiff I I ∞ g ∧ (∀ r, q σ hσ (g r) = q σ hσ r) ∧ g u = v := by
    rcases (involutionOrbitMap_eq_iff σ hσ u v).mp hOrbit with h | h
    · exact ⟨id, continuous_id, contMDiff_id, fun _ => rfl, h.symm⟩
    · exact ⟨σ, hCont, hSmooth, involutionOrbitMap_involution σ hσ, h.symm⟩
  have hCX : cx ∈ IsManifold.maximalAtlas I ∞ X := IsManifold.chart_mem_maximalAtlas x
  have hCY : cy ∈ IsManifold.maximalAtlas I ∞ X := IsManifold.chart_mem_maximalAtlas y
  have hU : u ∈ cx.source := sheetOpen_subset_chart (H := H) σ hCont hFree x hu
  have hV : g u ∈ cy.source := hgPoint.symm ▸ (sheetOpen_subset_chart (H := H) σ hCont hFree y hv)
  have hDiff := ((contMDiffAt_iff_of_mem_maximalAtlas hCX hCY hU hV).mp (hgSmooth u)).2
  have hzCX : z ∈ cx.target := hz.1.1.1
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
    have hW : g u ∈ sheetOpen (H := H) σ hCont hFree y := hgPoint.symm ▸ hv
    have hNearW := hC.eventually ((sheetOpen (H := H) σ hCont hFree y).isOpen.eventually_mem hW)
    filter_upwards [hOpen, hNearW] with w' hw' hW'
    have hQ := freeInvolutionOrbitChart_inverse (H := H) σ hσ hCont hFree x (I.symm w') hw'
    change g (cx.symm (I.symm w')) ∈ sheetOpen (H := H) σ hCont hFree y at hW'
    change I (d (c.symm (I.symm w'))) = I (cy (g (cx.symm (I.symm w'))))
    rw [hQ, ← hgOrbit (cx.symm (I.symm w')), freeInvolutionOrbitChart_forward (H := H) σ hσ hCont hFree y _ hW']
  have hSub : I.symm ⁻¹' (c.symm.trans d).source ∩ range I ⊆ range I := inter_subset_right
  exact (hDiff.mono hSub).congr_of_eventuallyEq (hNear.filter_mono nhdsWithin_le_nhds) hNear.self_of_nhds

end

end Uniruledness.AbelianCover
