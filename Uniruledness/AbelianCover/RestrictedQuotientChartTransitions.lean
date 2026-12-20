import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Smooth coordinate transitions persist under open restrictions and open-subset charts
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {Q H E : Type*} [TopologicalSpace Q] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ModelWithCorners ℝ E H)
  (P : Opens Q) (hP : Nonempty P)

/-- Restrict the source of a chart to an open set, and then regard it as
a chart on an open subspace of the original topological space. -/
def restrictedQuotientChart (c : OpenPartialHomeomorph Q H) (U : Opens Q) : OpenPartialHomeomorph P H :=
  (c.restrOpen U U.isOpen).subtypeRestr hP

theorem restrictedQuotientChart_source (c : OpenPartialHomeomorph Q H) (U : Opens Q) :
    (restrictedQuotientChart P hP c U).source = Subtype.val ⁻¹' (c.source ∩ U) := by
  rw [restrictedQuotientChart, OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.restrOpen_source]

private theorem restrictedQuotientChart_inverse (c : OpenPartialHomeomorph Q H) (U : Opens Q)
    (z : H) (hz : z ∈ (restrictedQuotientChart P hP c U).target) :
    z ∈ c.target ∧ ((restrictedQuotientChart P hP c U).symm z).val = c.symm z := by
  let e := c.restrOpen U U.isOpen
  have hz' : z ∈ e.target := e.subtypeRestr_target_subset hP hz
  have hSrc : e.symm z ∈ e.source := e.map_target hz'
  have hC : c.symm z ∈ c.source := by
    change e.symm z ∈ (c.restrOpen U U.isOpen).source at hSrc
    rw [OpenPartialHomeomorph.restrOpen_source] at hSrc
    exact hSrc.1
  have hBack : c (c.symm z) = z := e.right_inv hz'
  have hT : z ∈ c.target := hBack ▸ c.map_source hC
  have hEq := e.subtypeRestr_symm_apply hP hz
  exact ⟨hT, hEq⟩

/-- Smooth coordinate transitions remain smooth in the two restricted charts,
including at boundary points of the common model with corners. -/
theorem restrictedQuotientChart_transition_contDiffOn (c d : OpenPartialHomeomorph Q H) (U V : Opens Q)
    (h : ContDiffOn ℝ ∞ (I ∘ c.symm.trans d ∘ I.symm)
      (I.symm ⁻¹' (c.symm.trans d).source ∩ range I)) :
    ContDiffOn ℝ ∞ (I ∘ (restrictedQuotientChart P hP c U).symm.trans
      (restrictedQuotientChart P hP d V) ∘ I.symm)
      (I.symm ⁻¹' ((restrictedQuotientChart P hP c U).symm.trans
        (restrictedQuotientChart P hP d V)).source ∩ range I) := by
  let C := restrictedQuotientChart P hP c U
  let D := restrictedQuotientChart P hP d V
  let S := I.symm ⁻¹' (C.symm.trans D).source ∩ range I
  have hSub : S ⊆ I.symm ⁻¹' (c.symm.trans d).source ∩ range I := by
    intro w hw
    have h := restrictedQuotientChart_inverse P hP c U (I.symm w) hw.1.1
    refine ⟨⟨h.1, ?_⟩, hw.2⟩
    have hD : C.symm (I.symm w) ∈ D.source := hw.1.2
    rw [restrictedQuotientChart_source] at hD
    change c.symm (I.symm w) ∈ d.source
    rw [← h.2]
    exact hD.1
  apply (h.mono hSub).congr
  intro w hw
  have h := restrictedQuotientChart_inverse P hP c U (I.symm w) hw.1.1
  change I (D (C.symm (I.symm w))) = I (d (c.symm (I.symm w)))
  change I (d (C.symm (I.symm w)).val) = _
  rw [h.2]

/-- If the source restrictions are disjoint, their restricted charts have
an empty overlap, so there is no transition to check. -/
theorem restrictedQuotientChart_transition_disjoint (c d : OpenPartialHomeomorph Q H) (U V : Opens Q)
    (h : Disjoint (U : Set Q) V) :
    ContDiffOn ℝ ∞ (I ∘ (restrictedQuotientChart P hP c U).symm.trans
      (restrictedQuotientChart P hP d V) ∘ I.symm)
      (I.symm ⁻¹' ((restrictedQuotientChart P hP c U).symm.trans
        (restrictedQuotientChart P hP d V)).source ∩ range I) := by
  intro w hw
  let z := I.symm w
  let C := restrictedQuotientChart P hP c U
  let D := restrictedQuotientChart P hP d V
  have hC : C.symm z ∈ C.source := C.map_target hw.1.1
  have hD : C.symm z ∈ D.source := hw.1.2
  rw [restrictedQuotientChart_source] at hC hD
  exact (Set.disjoint_left.mp h hC.2 hD.2).elim

end

end Uniruledness.AbelianCover
