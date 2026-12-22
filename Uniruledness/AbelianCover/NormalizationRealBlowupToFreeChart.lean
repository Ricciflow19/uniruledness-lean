import Uniruledness.AbelianCover.NormalizationRealBlowupStandardCharts
import Uniruledness.AbelianCover.NormalizationRealBlowupFreeChartChanges
import Uniruledness.AbelianCover.NormalizationRealCylinderNativeChanges

/-!
# Smooth positively oriented transitions from radial to free charts
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev B := ℝ × (U × U)
private abbrev Y := NormalizationComplexCylinder
private abbrev X := NormalizationRealCylinderBlowup
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev I := 𝓡∂ 7
private abbrev L := normalizationCylinderHalfSpaceLinearEquiv
private abbrev Lb := normalizationBlowupHalfSpaceLinearEquiv
private abbrev J := splitComplexCoordinateLinearEquiv
private abbrev orbitMap := normalizationComplexCylinderOrbitProjection

/-- The blow-down in ordinary split time and ambient reflection
coordinates is exactly the radial coordinate formula. -/
theorem normalizationRealBlowupRepresentative_timeSplit (p : F) (i : Fin 4)
    (u : normalizationRealBlowupParamDomain p i) :
    realNormalBlowupTimeSplit i u.val =
      ((normalizationRealBlowupRepresentative p i u.val).2.val,
        (normalizationRealReflectionChart p).ambientChart (normalizationRealBlowupRepresentative p i u.val).1) := by
  let C := normalizationRealReflectionChart p
  let v := realNormalBlowupAmbientPoint i u.val
  let x := normalizationRealBlowupRepresentative p i u.val
  have h := normalizationComplexCylinderReflectionChart_symm_apply p v u.property.2
  have hTarget := (normalizationComplexCylinderReflectionChart_target p v).mp u.property.2
  change x.1 = C.ambientChart.symm (normalizationRealCylinderAmbient v) ∧ x.2.val = normalizationRealCylinderTime v at h
  have hCoord : C.ambientChart x.1 = normalizationRealCylinderAmbient v := by
    rw [h.1, C.ambientChart.right_inv hTarget.1]
  rw [h.2, hCoord]
  rfl

/-- The radial blow-down in the common Euclidean model has strictly
positive determinant at positive radius. -/
theorem normalizationRealBlowupRadialExtension_smooth_positive (i : Fin 4) (w : E)
    (hw : 0 < (Lb.symm w).1) :
    ContDiffAt ℝ ∞ (fun v : E => Lb (realNormalBlowupTimeSplit i (Lb.symm v))) w ∧
      0 < (fderiv ℝ (fun v : E => Lb (realNormalBlowupTimeSplit i (Lb.symm v))) w).toLinearMap.det := by
  let u := Lb.symm w
  let G := realNormalBlowupTimeSplit i
  have hG : ContDiff ℝ ∞ G := realNormalBlowupTimeSplit_contDiff i
  have hD := (Lb.hasFDerivAt.comp w ((hG.differentiable (by simp) u).hasFDerivAt.comp w Lb.symm.hasFDerivAt)).fderiv
  change fderiv ℝ (fun v : E => Lb (G (Lb.symm v))) w = _ at hD
  refine ⟨Lb.contDiff.comp_contDiffAt w (hG.contDiffAt.comp w Lb.symm.contDiff.contDiffAt), ?_⟩
  rw [hD]
  change 0 < (Lb.toLinearMap.comp ((fderiv ℝ G u).toLinearMap.comp Lb.symm.toLinearMap)).det
  rw [show (Lb.toLinearMap.comp ((fderiv ℝ G u).toLinearMap.comp Lb.symm.toLinearMap)).det =
      (fderiv ℝ G u).toLinearMap.det from LinearMap.det_conj _ Lb.toLinearEquiv,
    realNormalBlowupTimeSplit_det]
  exact pow_pos hw 3

/-- Ordinary extension from a radial model to a chosen cylinder sheet,
using the sign of its representative. -/
def normalizationRealBlowupToFreeExtension (p : F) (i : Fin 4) (A : NormalizationCylinderFreeSheet)
    (reflect : Bool) (w : E) : E :=
  normalizationRealCylinderNativeTransition p A.base A.upper reflect (Lb (realNormalBlowupTimeSplit i (Lb.symm w)))

set_option maxHeartbeats 14000000 in
theorem normalizationRealBlowupToFreeExtension_smooth_positive (p : F) (i : Fin 4) (A : NormalizationCylinderFreeSheet)
    (reflect : Bool) (w : E) (u : normalizationRealBlowupParamDomain p i) (hu : u.val = Lb.symm w)
    (hPos : 0 < u.val.1)
    (hSrc : normalizationComplexCylinderAction reflect (normalizationRealBlowupRepresentative p i u.val) ∈ A.domain) :
    ContDiffAt ℝ ∞ (normalizationRealBlowupToFreeExtension p i A reflect) w ∧
      0 < (fderiv ℝ (normalizationRealBlowupToFreeExtension p i A reflect) w).toLinearMap.det := by
  let C := normalizationRealReflectionChart p
  let x := normalizationRealBlowupRepresentative p i u.val
  let G (v : E) := Lb (realNormalBlowupTimeSplit i (Lb.symm v))
  let T := normalizationRealCylinderNativeTransition p A.base A.upper reflect
  have hG := normalizationRealBlowupRadialExtension_smooth_positive i w (hu ▸ hPos)
  have hRaw : realNormalBlowupTimeSplit i (Lb.symm w) = (x.2.val, C.ambientChart x.1) := by
    rw [← hu]
    exact normalizationRealBlowupRepresentative_timeSplit p i u
  have hL : J.symm (L.symm (G w)).2 = C.ambientChart x.1 := by
    change J.symm (L.symm (Lb (realNormalBlowupTimeSplit i (Lb.symm w)))).2 = _
    rw [hRaw]
    change J.symm (L.symm (L (x.2.val, J (C.ambientChart x.1)))).2 = _
    rw [L.symm_apply_apply, J.symm_apply_apply]
  have hRep := normalizationRealBlowupRepresentative_mem_source p i u.val u.property
  have hx : x.1 ∈ C.ambientChart.source :=
    ((normalizationComplexCylinderReflectionChart_source p x).mp hRep).1
  have hTarget : J.symm (L.symm (G w)).2 ∈ C.ambientChart.target := by
    rw [hL]
    exact C.ambientChart.map_source hx
  have hSource : normalizationComplexCylinderBaseAction reflect
      (C.ambientChart.symm (J.symm (L.symm (G w)).2)) ∈ A.base.chart.source := by
    rw [hL, C.ambientChart.left_inv hx]
    rw [← (normalizationComplexCylinderAction_coordinates reflect x).1]
    exact ((normalizationComplexCylinderHalfChart_source A.base A.upper _).mp (A.subset_chart hSrc)).1
  have hT := normalizationRealCylinderNativeTransition_smooth_positive p A.base A.upper reflect (G w) hTarget hSource
  have hComp : ContDiffAt ℝ ∞ (T ∘ G) w := hT.1.comp w hG.1
  refine ⟨hComp, ?_⟩
  have hD := ((hT.1.differentiableAt (by simp)).hasFDerivAt.comp w (hG.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (normalizationRealBlowupToFreeExtension p i A reflect) w = _ at hD
  rw [hD]
  change 0 < ((fderiv ℝ T (G w)).toLinearMap.comp (fderiv ℝ G w).toLinearMap).det
  rw [LinearMap.det_comp]
  exact mul_pos hT.2 hG.2

private theorem action_orbit (reflect : Bool) (x : Y) :
    orbitMap (normalizationComplexCylinderAction reflect x) = orbitMap x := by
  cases reflect
  · rfl
  · exact involutionOrbitMap_involution normalizationComplexCylinderReflection normalizationComplexCylinderReflection_involutive x

set_option maxHeartbeats 18000000 in
/-- The actual radial chart and the actual free sheet chart have a
smooth transition of positive Jacobian on their positive-radius
intersection. -/
theorem normalizationRealBlowupToFree_transition_point (p : F) (i : Fin 4) (A : NormalizationCylinderFreeSheet)
    (w : E)
    (hw : w ∈ I.symm ⁻¹' ((normalizationRealBlowupStandardChart p i).symm.trans A.blowupChart).source ∩ range I) :
    ContDiffWithinAt ℝ ∞ (I ∘ ((normalizationRealBlowupStandardChart p i).symm.trans A.blowupChart) ∘ I.symm)
      (I.symm ⁻¹' ((normalizationRealBlowupStandardChart p i).symm.trans A.blowupChart).source ∩ range I) w ∧
    0 < (fderivWithin ℝ (I ∘ ((normalizationRealBlowupStandardChart p i).symm.trans A.blowupChart) ∘ I.symm)
      (range I) w).toLinearMap.det := by
  let c := normalizationRealBlowupStandardChart p i
  let d := A.blowupChart
  let ca := normalizationComplexCylinderReflectionChart p
  let cb := normalizationComplexCylinderHalfChart A.base A.upper
  obtain ⟨u, hu, hc⟩ := normalizationRealBlowupStandardChart_inverse p i w hw.2 hw.1.1
  let x := normalizationRealBlowupRepresentative p i u.val
  let z := cb.symm (d (c.symm (I.symm w)))
  obtain ⟨_, hz, y, hy, hY⟩ := A.blowupChart_inverse _ (d.map_source hw.1.2)
  have hParam : normalizationRealBlowupParam p i u = Sum.inl y := hc.symm.trans
    ((d.left_inv (show c.symm (I.symm w) ∈ d.source from hw.1.2)).symm.trans hy)
  have hNZ : u.val.1 ≠ 0 := by
    intro h
    rw [normalizationRealBlowupParam_zero p i u h] at hParam
    contradiction
  have hPos : 0 < u.val.1 := lt_of_le_of_ne u.property.1 (Ne.symm hNZ)
  obtain ⟨y', hy', hY'⟩ := normalizationRealBlowupParam_nonzero p i u hNZ
  have hEq : y' = y := Sum.inl.inj (hy'.symm.trans hParam)
  have hOrb : orbitMap x = orbitMap z := hY'.symm.trans ((congrArg Subtype.val hEq).trans hY)
  obtain ⟨r, hAct⟩ : ∃ r : Bool, normalizationComplexCylinderAction r x = z := by
    rcases (involutionOrbitMap_eq_iff normalizationComplexCylinderReflection
      normalizationComplexCylinderReflection_involutive x z).mp hOrb with he | he
    · exact ⟨false, he.symm⟩
    · exact ⟨true, he.symm⟩
  have hActMem : normalizationComplexCylinderAction r x ∈ A.domain := hAct.symm ▸ hz
  let G := normalizationRealBlowupToFreeExtension p i A r
  have hSmooth := normalizationRealBlowupToFreeExtension_smooth_positive p i A r w u hu hPos hActMem
  let rep (v : E) := normalizationRealBlowupRepresentative p i (Lb.symm v)
  have hRepAt : rep w = x := by change normalizationRealBlowupRepresentative p i (Lb.symm w) = _; rw [← hu]
  have hRepCont : ContinuousAt rep w := by
    have hT : realNormalBlowupAmbientPoint i (Lb.symm w) ∈ ca.target := hu ▸ u.property.2
    have hInner : ContinuousAt (fun v : E => realNormalBlowupAmbientPoint i (Lb.symm v)) w :=
      ((realNormalBlowupAmbientPoint_contDiff i).continuous.comp Lb.symm.continuous).continuousAt
    exact ContinuousAt.comp (f := fun v : E => realNormalBlowupAmbientPoint i (Lb.symm v)) (x := w)
      (ca.symm.continuousAt hT) hInner
  have hNearT : ∀ᶠ v in 𝓝 w, I.symm v ∈ c.target :=
    I.continuous_symm.continuousAt.eventually (c.open_target.eventually_mem hw.1.1)
  have hNearPos : ∀ᶠ v in 𝓝 w, 0 < (Lb.symm v).1 := by
    have hMem : (Lb.symm w).1 ∈ Ioi (0 : ℝ) := hu ▸ hPos
    exact (continuous_fst.comp Lb.symm.continuous).continuousAt.eventually (isOpen_Ioi.eventually_mem hMem)
  have hMem : normalizationComplexCylinderAction r (rep w) ∈ A.domain := hRepAt.symm ▸ hActMem
  have hNearSheet : ∀ᶠ v in 𝓝 w, normalizationComplexCylinderAction r (rep v) ∈ A.domain :=
    ((normalizationComplexCylinderAction_continuous r).continuousAt.comp hRepCont).eventually
      (A.domain.isOpen.eventually_mem hMem)
  let T : E → E := I ∘ (c.symm.trans d) ∘ I.symm
  have hEqAt (v : E) (hR : v ∈ range I) (hT : I.symm v ∈ c.target)
      (hP : 0 < (Lb.symm v).1) (hS : normalizationComplexCylinderAction r (rep v) ∈ A.domain) :
      T v = G v := by
    obtain ⟨u', hu', hc'⟩ := normalizationRealBlowupStandardChart_inverse p i v hR hT
    let x' := normalizationRealBlowupRepresentative p i u'.val
    have hPos' : 0 < u'.val.1 := hu'.symm ▸ hP
    obtain ⟨q, hq, hQ⟩ := normalizationRealBlowupParam_nonzero p i u' hPos'.ne'
    have hRep' : rep v = x' := by change normalizationRealBlowupRepresentative p i (Lb.symm v) = _; rw [← hu']
    have hS' : normalizationComplexCylinderAction r x' ∈ A.domain := hRep' ▸ hS
    have hApp : d (Sum.inl q) = cb (normalizationComplexCylinderAction r x') :=
      A.blowupChart_apply _ hS' q (hQ.trans (action_orbit r x').symm)
    have hRaw : realNormalBlowupTimeSplit i (Lb.symm v) =
        (x'.2.val, (normalizationRealReflectionChart p).ambientChart x'.1) := by
      rw [← hu']
      exact normalizationRealBlowupRepresentative_timeSplit p i u'
    change I (d (c.symm (I.symm v))) = normalizationRealBlowupToFreeExtension p i A r v
    rw [hc', hq, hApp]
    unfold normalizationRealBlowupToFreeExtension
    rw [hRaw]
    exact (normalizationRealCylinderNativeTransition_agrees p A.base A.upper r x'
      (normalizationRealBlowupRepresentative_mem_source p i u'.val u'.property)).symm
  have hNear : T =ᶠ[𝓝[range I] w] G := by
    filter_upwards [hNearT.filter_mono nhdsWithin_le_nhds, hNearPos.filter_mono nhdsWithin_le_nhds,
      hNearSheet.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hT hP hS hR
    exact hEqAt v hR hT hP hS
  have hEqW := hEqAt w hw.2 hw.1.1 (hu ▸ hPos) hMem
  refine ⟨?_, ?_⟩
  · apply (hSmooth.1.contDiffWithinAt (s := range I)).mono inter_subset_right |>.congr_of_eventuallyEq
    · exact hNear.filter_mono (nhdsWithin_mono _ inter_subset_right)
    · exact hEqW
  · change 0 < (fderivWithin ℝ T (range I) w).toLinearMap.det
    rw [hNear.fderivWithin_eq hEqW,
      (hSmooth.1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.fderivWithin (I.uniqueDiffOn w hw.2)]
    exact hSmooth.2

end

end Uniruledness.AbelianCover
