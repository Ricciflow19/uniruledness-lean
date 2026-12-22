import Uniruledness.AbelianCover.NormalizationRealBlowupBoundary
import Uniruledness.AbelianCover.HalfSpaceBoundaryCoordinateExtensions

/-!
# Ordinary smooth boundary-chart extensions on the actual resolution
-/

namespace Uniruledness.AbelianCover

open Set Function Filter Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev X := NormalizationRealCylinderBlowup
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev L := normalizationBlowupHalfSpaceLinearEquiv

local instance blowupBoundaryExtensionCharts : ChartedSpace (EuclideanHalfSpace (6 + 1)) X := normalizationRealBlowupChartedSpace
local instance blowupBoundaryExtensionSmooth : IsManifold (𝓡∂ (6 + 1)) ∞ X := normalizationRealBlowup_isManifold

/-- An overlap of a radial chart and an ordinary free chart has no
zero-radius point. -/
theorem normalizationRealBlowupToFree_overlap_no_zero (p : F) (i : Fin 4) (A : NormalizationCylinderFreeSheet)
    (w : E)
    (hw : w ∈ halfSpaceCoordinateOverlap (normalizationRealBlowupStandardChart p i) A.blowupChart) :
    w 0 ≠ 0 := by
  intro hzero
  let c := normalizationRealBlowupStandardChart p i
  obtain ⟨u, hu, hInv⟩ := normalizationRealBlowupStandardChart_inverse p i w hw.2 hw.1.1
  have hR : u.val.1 = 0 := by rw [hu, normalizationBlowupHalfSpaceLinearEquiv_symm_first, hzero]
  have hSrc : c.symm (I.symm w) ∈ A.blowupChart.source := hw.1.2
  have hFree : c.symm (I.symm w) ∈ range (Sum.inl : O → X) := hSrc.1
  rw [hInv, normalizationRealBlowupParam_zero p i u hR] at hFree
  obtain ⟨y, hy⟩ := hFree
  contradiction

theorem normalizationRealBlowupFromFree_overlap_no_zero (A : NormalizationCylinderFreeSheet) (p : F) (i : Fin 4)
    (w : E) (hw : w ∈ halfSpaceCoordinateOverlap A.blowupChart (normalizationRealBlowupStandardChart p i)) :
    w 0 ≠ 0 := by
  intro hZero
  let c := A.blowupChart
  let d := normalizationRealBlowupStandardChart p i
  let x := c.symm (I.symm w)
  have hc : c ∈ atlas H X := mem_range_self (Sum.inl A)
  have hd : d ∈ atlas H X := mem_range_self (Sum.inr (p, i))
  have hx := c.map_target hw.1.1
  have hD : x ∈ d.source := hw.1.2
  have hC : I.IsBoundaryPoint x := by
    apply (halfSpaceBoundaryPoint_iff_chart_zero c hc x hx).mpr
    change (I (c (c.symm (I.symm w)))) 0 = 0
    rw [c.right_inv hw.1.1, I.right_inv hw.2]
    exact hZero
  have hAt : (I (d x)) 0 = 0 := (halfSpaceBoundaryPoint_iff_chart_zero d hd x hD).mp hC
  exact normalizationRealBlowupToFree_overlap_no_zero p i A _ (halfSpaceCoordinateOverlap_reverse c d w hw) hAt

/-- Every actual boundary chart change of the compact oriented
resolution has a smooth extension to an ordinary open neighborhood
of the real boundary hyperplane. -/
theorem normalizationRealBlowup_boundaryExtensionAtlas :
    HalfSpaceBoundaryExtensionAtlas 6 X := by
  rintro c e ⟨a, rfl⟩ ⟨b, rfl⟩ w hw hzero
  cases a with
  | inl A =>
    cases b with
    | inl B =>
      obtain ⟨r, hDom, hEq⟩ := normalizationRealBlowupFreeChart_transition_localFormula A B w hw
      exact ⟨normalizationCylinderActionTransition A.base B.base A.upper B.upper r,
        normalizationCylinderActionTransition_eventually_smooth A.base B.base A.upper B.upper r w hDom, hEq⟩
    | inr B => exact (normalizationRealBlowupFromFree_overlap_no_zero A B.1 B.2 w hw hzero).elim
  | inr A =>
    cases b with
    | inl B => exact (normalizationRealBlowupToFree_overlap_no_zero A.1 A.2 B w hw hzero).elim
    | inr B =>
      let f (v : E) := L (realNormalBlowupTransition (normalizationRealCylinderTransition A.1 B.1) A.2 B.2 (L.symm v))
      have h := normalizationRealBlowupStandardChart_transition A.1 B.1 A.2 B.2 w hw
      have hNear : ∀ᶠ v in 𝓝 w, L.symm v ∈ normalizationRealBlowupTransitionDomain A.1 B.1 A.2 B.2 :=
        L.symm.continuous.continuousAt.eventually
          ((normalizationRealBlowupTransitionDomain_isOpen A.1 B.1 A.2 B.2).eventually_mem h.2)
      refine ⟨f, ?_, ?_⟩
      · filter_upwards [hNear] with v hv
        have hF := (normalizationRealBlowupTransition_contDiffOn A.1 B.1 A.2 B.2).contDiffAt
          ((normalizationRealBlowupTransitionDomain_isOpen A.1 B.1 A.2 B.2).mem_nhds hv)
        exact L.contDiff.comp_contDiffAt v (hF.comp v L.symm.contDiff.contDiffAt)
      · have hEv : ∀ᶠ v in 𝓝[range I] w, v ∈ halfSpaceCoordinateOverlap
              (normalizationRealBlowupStandardChart A.1 A.2) (normalizationRealBlowupStandardChart B.1 B.2) :=
          halfSpaceCoordinateOverlap_mem_nhdsWithin _ _ w hw
        exact hEv.mono (fun v hv => (normalizationRealBlowupStandardChart_transition A.1 B.1 A.2 B.2 v hv).1)

end

end Uniruledness.AbelianCover
