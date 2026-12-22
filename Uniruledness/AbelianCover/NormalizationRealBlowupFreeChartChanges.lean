import Uniruledness.AbelianCover.NormalizationRealBlowupFreeCharts

/-!
# Smooth positively oriented transitions of the ordinary free sheets
-/

namespace Uniruledness.AbelianCover

open Set Function Filter Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Y := NormalizationComplexCylinder
private abbrev X := NormalizationRealCylinderBlowup
private abbrev Q := NormalizationComplexCylinderOrbit
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev orbitMap := normalizationComplexCylinderOrbitProjection

private theorem action_orbit (reflect : Bool) (x : Y) :
    orbitMap (normalizationComplexCylinderAction reflect x) = orbitMap x := by
  cases reflect
  · rfl
  · exact involutionOrbitMap_involution normalizationComplexCylinderReflection normalizationComplexCylinderReflection_involutive x

set_option maxHeartbeats 16000000 in
/-- A local ordinary coordinate formula for the actual free-sheet
transition, after choosing the identity or the cylinder involution. -/
theorem normalizationRealBlowupFreeChart_transition_localFormula (A B : NormalizationCylinderFreeSheet)
    (w : E)
    (hw : w ∈ I.symm ⁻¹' (A.blowupChart.symm.trans B.blowupChart).source ∩ range I) :
    ∃ r : Bool, w ∈ normalizationCylinderActionTransitionDomain A.base B.base A.upper B.upper r ∧
      (I ∘ (A.blowupChart.symm.trans B.blowupChart) ∘ I.symm) =ᶠ[𝓝[range I] w]
        normalizationCylinderActionTransition A.base B.base A.upper B.upper r := by
  let c := A.blowupChart
  let d := B.blowupChart
  let ca := normalizationComplexCylinderHalfChart A.base A.upper
  let cb := normalizationComplexCylinderHalfChart B.base B.upper
  let x := ca.symm (I.symm w)
  let z := cb.symm (d (c.symm (I.symm w)))
  obtain ⟨hxT, hx, y, hy, hY⟩ := A.blowupChart_inverse (I.symm w) hw.1.1
  have hDtarget : d (c.symm (I.symm w)) ∈ d.target := d.map_source hw.1.2
  obtain ⟨hzT, hz, y', hy', hY'⟩ := B.blowupChart_inverse _ hDtarget
  have hEq : y' = y := by
    apply Sum.inl.inj
    rw [← hy', ← hy]
    exact d.left_inv (show c.symm (I.symm w) ∈ d.source from hw.1.2)
  have hOrb : orbitMap x = orbitMap z := hY.symm.trans ((congrArg Subtype.val hEq.symm).trans hY')
  obtain ⟨r, hAct⟩ : ∃ r : Bool, normalizationComplexCylinderAction r x = z := by
    rcases (involutionOrbitMap_eq_iff normalizationComplexCylinderReflection
      normalizationComplexCylinderReflection_involutive x z).mp hOrb with he | he
    · exact ⟨false, he.symm⟩
    · exact ⟨true, he.symm⟩
  let F := normalizationCylinderActionTransition A.base B.base A.upper B.upper r
  have hDom : w ∈ normalizationCylinderActionTransitionDomain A.base B.base A.upper B.upper r :=
    ⟨hw.2, hxT, hAct.symm ▸ B.subset_chart hz⟩
  have hNearT : ∀ᶠ v in 𝓝 w, I.symm v ∈ c.target :=
    I.continuous_symm.continuousAt.eventually (c.open_target.eventually_mem hw.1.1)
  have hActMem : normalizationComplexCylinderAction r x ∈ B.domain := hAct.symm ▸ hz
  have hNearSheet : ∀ᶠ v in 𝓝 w, normalizationComplexCylinderAction r (ca.symm (I.symm v)) ∈ B.domain :=
    ((normalizationComplexCylinderAction_continuous r).continuousAt.comp
      ((ca.symm.continuousAt hxT).comp I.continuous_symm.continuousAt)).eventually
        (B.domain.isOpen.eventually_mem hActMem)
  let G : E → E := I ∘ (c.symm.trans d) ∘ I.symm
  have hEqAt (v : E) (hvR : v ∈ range I) (hvT : I.symm v ∈ c.target)
      (hvS : normalizationComplexCylinderAction r (ca.symm (I.symm v)) ∈ B.domain) :
      G v = F v := by
    let xx := ca.symm (I.symm v)
    obtain ⟨hCa, _, q, hq, hQ⟩ := A.blowupChart_inverse (I.symm v) hvT
    have hB : normalizationComplexCylinderAction r xx ∈ B.domain := hvS
    have hApp : d (Sum.inl q) = cb (normalizationComplexCylinderAction r xx) :=
      B.blowupChart_apply _ hB q (hQ.trans (action_orbit r xx).symm)
    change I (d (c.symm (I.symm v))) = F v
    rw [hq, hApp]
    exact normalizationCylinderActionTransition_agrees A.base B.base A.upper B.upper r v
      ⟨hvR, hCa, B.subset_chart hB⟩
  have hNear : G =ᶠ[𝓝[range I] w] F := by
    filter_upwards [hNearT.filter_mono nhdsWithin_le_nhds, hNearSheet.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hvT hvS hvR
    exact hEqAt v hvR hvT hvS
  exact ⟨r, hDom, hNear⟩

/-- Two actual ordinary blow-up free-sheet charts have smooth
transitions of positive Jacobian determinant. -/
theorem normalizationRealBlowupFreeChart_transition_point (A B : NormalizationCylinderFreeSheet)
    (w : E)
    (hw : w ∈ I.symm ⁻¹' (A.blowupChart.symm.trans B.blowupChart).source ∩ range I) :
    ContDiffWithinAt ℝ ∞ (I ∘ (A.blowupChart.symm.trans B.blowupChart) ∘ I.symm)
      (I.symm ⁻¹' (A.blowupChart.symm.trans B.blowupChart).source ∩ range I) w ∧
    0 < (fderivWithin ℝ (I ∘ (A.blowupChart.symm.trans B.blowupChart) ∘ I.symm) (range I) w).toLinearMap.det := by
  obtain ⟨r, hDom, hNear⟩ := normalizationRealBlowupFreeChart_transition_localFormula A B w hw
  have hSmooth := normalizationCylinderActionTransition_smooth_positive A.base B.base A.upper B.upper r w hDom
  have hEqW := hNear.self_of_nhdsWithin hw.2
  refine ⟨?_, ?_⟩
  · apply (hSmooth.1.contDiffWithinAt (s := range I)).mono inter_subset_right |>.congr_of_eventuallyEq
    · exact hNear.filter_mono (nhdsWithin_mono _ inter_subset_right)
    · exact hEqW
  · rw [hNear.fderivWithin_eq hEqW,
      (hSmooth.1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.fderivWithin (I.uniqueDiffOn w hw.2)]
    exact hSmooth.2

theorem normalizationRealBlowupFreeChart_transition_contDiffOn (A B : NormalizationCylinderFreeSheet) :
    ContDiffOn ℝ ∞ (I ∘ (A.blowupChart.symm.trans B.blowupChart) ∘ I.symm)
      (I.symm ⁻¹' (A.blowupChart.symm.trans B.blowupChart).source ∩ range I) :=
  fun w hw => (normalizationRealBlowupFreeChart_transition_point A B w hw).1

end

end Uniruledness.AbelianCover
