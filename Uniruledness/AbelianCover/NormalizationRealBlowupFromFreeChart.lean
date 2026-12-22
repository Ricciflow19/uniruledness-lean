import Uniruledness.AbelianCover.NormalizationRealBlowupToFreeChart

/-!
# Smooth transitions from ordinary free sheets to radial charts
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev W := Fin 3 → ℂ
private abbrev Ambient := U × V
private abbrev B := ℝ × (U × U)
private abbrev Y := NormalizationComplexCylinder
private abbrev X := NormalizationRealCylinderBlowup
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev I := 𝓡∂ 7
private abbrev L := normalizationCylinderHalfSpaceLinearEquiv
private abbrev Lb := normalizationBlowupHalfSpaceLinearEquiv
private abbrev L0 := realProjectivePivotSplit 0
private abbrev orbitMap := normalizationComplexCylinderOrbitProjection

/-- The positive radial coordinate is the absolute pivot; its ratios
and base coordinates are invariant under reversal of the representative. -/
def normalizationRealBlowupAbsoluteCoordinates (i : Fin 4) (v : Ambient) : B :=
  (|v.2 i|, v.1, realProjectivePivotCoordinates i (fun k => v.2 k.val / v.2 i))

theorem normalizationRealBlowupAbsoluteCoordinates_contDiffAt (i : Fin 4) (v : Ambient)
    (hi : v.2 i ≠ 0) :
    ContDiffAt ℝ ∞ (normalizationRealBlowupAbsoluteCoordinates i) v := by
  have hCoord (j : Fin 4) : ContDiffAt ℝ ∞ (fun z : Ambient => z.2 j) v :=
    ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).contDiff.contDiffAt).comp v contDiff_snd.contDiffAt
  have hAbs : ContDiffAt ℝ ∞ (fun z : Ambient => |z.2 i|) v := by
    rcases lt_or_gt_of_ne hi with hNeg | hPos
    · have hNear : ∀ᶠ z in 𝓝 v, z.2 i < 0 :=
        (hCoord i).continuousAt.eventually (isOpen_Iio.eventually_mem hNeg)
      exact ((hCoord i).neg).congr_of_eventuallyEq (hNear.mono (fun z hz => abs_of_neg hz))
    · have hMem : v.2 i ∈ Ioi (0 : ℝ) := hPos
      have hNear : ∀ᶠ z in 𝓝 v, 0 < z.2 i :=
        (hCoord i).continuousAt.eventually (isOpen_Ioi.eventually_mem hMem)
      exact (hCoord i).congr_of_eventuallyEq (hNear.mono (fun z hz => abs_of_pos hz))
  have hRatio : ContDiffAt ℝ ∞ (fun z : Ambient => (fun j : {j : Fin 4 // j ≠ i} => z.2 j.val / z.2 i)) v :=
    contDiffAt_pi.mpr (fun j => (hCoord j.val).div (hCoord i) hi)
  exact hAbs.prodMk (contDiff_fst.contDiffAt.prodMk
    ((realProjectivePivotCoordinates i).contDiff.comp_contDiffAt v hRatio))

/-- The radial chart coordinates of any free point are computed by
the invariant absolute-pivot formula on any cylinder representative. -/
theorem normalizationRealBlowupPartialChart_apply_free (p : F) (i : Fin 4) (x : Y) (y : O)
    (hy : y.val = orbitMap x)
    (hx : x ∈ (normalizationComplexCylinderReflectionChart p).source)
    (hi : (normalizationComplexCylinderReflectionChart p x).2 i ≠ 0) :
    (normalizationRealBlowupPartialChart p i (Sum.inl y)).val =
      normalizationRealBlowupAbsoluteCoordinates i (normalizationComplexCylinderReflectionChart p x) := by
  let e := normalizationComplexCylinderReflectionChart p
  rcases lt_or_gt_of_ne hi with hNeg | hPos
  · have hRef := normalizationComplexCylinderReflectionChart_reflection p x hx
    have hP : 0 < (e (normalizationComplexCylinderReflection x)).2 i := by
      change 0 < (normalizationComplexCylinderReflectionChart p (normalizationComplexCylinderReflection x)).2 i
      rw [hRef.2]
      exact neg_pos.mpr hNeg
    obtain ⟨w, hw, a, ha, hA⟩ := normalizationRealBlowupPositiveCoordinates_param p i
      (normalizationComplexCylinderReflection x) hRef.1 hP
    have hEq : a = y := Subtype.ext (hA.trans ((involutionOrbitMap_involution _ _ x).trans hy.symm))
    rw [hEq] at ha
    rw [← ha, normalizationRealBlowupPartialChart_apply_param, hw, hRef.2]
    unfold normalizationRealBlowupPositiveCoordinates normalizationRealBlowupAbsoluteCoordinates
    change (-((e x).2 i), (e x).1, realProjectivePivotCoordinates i (fun k => (-(e x).2 k.val) / (-(e x).2 i))) =
      (|(e x).2 i|, (e x).1, realProjectivePivotCoordinates i (fun k => (e x).2 k.val / (e x).2 i))
    have hNeg' : (e x).2 i < 0 := hNeg
    rw [abs_of_neg hNeg']
    simp
  · obtain ⟨w, hw, a, ha, hA⟩ := normalizationRealBlowupPositiveCoordinates_param p i x hx hPos
    have hEq : a = y := Subtype.ext (hA.trans hy.symm)
    rw [hEq] at ha
    rw [← ha, normalizationRealBlowupPartialChart_apply_param, hw]
    change ((e x).2 i, (e x).1, realProjectivePivotCoordinates i (fun k => (e x).2 k.val / (e x).2 i)) =
      (|(e x).2 i|, (e x).1, realProjectivePivotCoordinates i (fun k => (e x).2 k.val / (e x).2 i))
    rw [abs_of_pos hPos]

/-- Ordinary cylinder coordinates in an analytic free sheet, expressed
in the reflection chart's homogeneous normal model. -/
def normalizationRealCylinderFromNative (p : F) (A : NormalizationComplexAnalyticChart)
    (upper : Bool) (w : E) : Ambient :=
  let C := normalizationRealReflectionChart p
  let u := L.symm w
  let v := (normalizationCylinderSideLinear upper).symm u.2
  let z := C.coordinates (C.base.chart (A.chart.symm v))
  (z.1, L0 (normalizationCylinderOutwardTime upper u.1, z.2))

/-- The native-to-reflection extension is smooth at every cylinder
point contained in both corresponding chart domains. -/
theorem normalizationRealCylinderFromNative_smooth (p : F) (A : NormalizationComplexAnalyticChart)
    (upper : Bool) (x : Y)
    (hx : x ∈ (normalizationComplexCylinderHalfChart A upper).source)
    (hp : x ∈ (normalizationComplexCylinderReflectionChart p).source) :
    ContDiffAt ℝ ∞ (normalizationRealCylinderFromNative p A upper)
      (I (normalizationComplexCylinderHalfChart A upper x)) := by
  let C := normalizationRealReflectionChart p
  let w := I (normalizationComplexCylinderHalfChart A upper x)
  let Ja := normalizationCylinderSideLinear upper
  let v (s : E) := Ja.symm (L.symm s).2
  let T (z : W) := C.base.chart (A.chart.symm z)
  let G (s : E) := C.coordinates (T (v s))
  have hW : L.symm w = (normalizationCylinderInwardTime upper x.2.val, Ja (A.chart x.1)) := by
    change L.symm (I (normalizationComplexCylinderHalfChart A upper x)) = _
    rw [normalizationComplexCylinderHalfChart_apply, L.symm_apply_apply]
  have hV : v w = A.chart x.1 := by
    change Ja.symm (L.symm w).2 = _
    rw [hW, Ja.symm_apply_apply]
  have hA := (normalizationComplexCylinderHalfChart_source A upper x).mp hx
  have hC : x.1 ∈ C.ambientChart.source := ((normalizationComplexCylinderReflectionChart_source p x).mp hp).1
  have hBase : A.chart.symm (v w) ∈ C.base.chart.source := by
    rw [hV, A.chart.left_inv hA.1]
    exact hC.1
  have hvT : v w ∈ A.chart.target := hV.symm ▸ A.chart.map_source hA.1
  have hT : ContDiffAt ℝ ∞ T (v w) :=
    ((A.transition_analyticAt C.base (v w) hvT hBase).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hTV : T (v w) ∈ C.coordinates.source := by
    change C.base.chart (A.chart.symm (v w)) ∈ _
    rw [hV, A.chart.left_inv hA.1]
    exact hC.2
  have hCoord := C.smooth.contDiffAt (C.coordinates.open_source.mem_nhds hTV)
  have hVdiff : ContDiff ℝ ∞ v := Ja.symm.contDiff.comp (contDiff_snd.comp L.symm.contDiff)
  have hG : ContDiffAt ℝ ∞ G w := hCoord.comp w (hT.comp w hVdiff.contDiffAt)
  have ht : ContDiff ℝ ∞ (fun s : E => normalizationCylinderOutwardTime upper (L.symm s).1) :=
    contDiff_const.mul ((contDiff_fst.comp L.symm.contDiff).sub contDiff_const)
  exact (contDiff_fst.contDiffAt.comp w hG).prodMk
    (L0.contDiff.comp_contDiffAt w (ht.contDiffAt.prodMk (contDiff_snd.contDiffAt.comp w hG)))

theorem normalizationRealCylinderFromNative_agrees (p : F) (A : NormalizationComplexAnalyticChart)
    (upper : Bool) (x : Y) (hx : x ∈ (normalizationComplexCylinderHalfChart A upper).source) :
    normalizationRealCylinderFromNative p A upper (I (normalizationComplexCylinderHalfChart A upper x)) =
      normalizationComplexCylinderReflectionChart p x := by
  let C := normalizationRealReflectionChart p
  let Ja := normalizationCylinderSideLinear upper
  have hA := (normalizationComplexCylinderHalfChart_source A upper x).mp hx
  rw [normalizationComplexCylinderHalfChart_apply]
  unfold normalizationRealCylinderFromNative
  rw [L.symm_apply_apply]
  change ((C.coordinates (C.base.chart (A.chart.symm (Ja.symm (Ja (A.chart x.1)))))).1,
    L0 (normalizationCylinderOutwardTime upper (normalizationCylinderInwardTime upper x.2.val),
      (C.coordinates (C.base.chart (A.chart.symm (Ja.symm (Ja (A.chart x.1)))))).2)) = _
  rw [Ja.symm_apply_apply, A.chart.left_inv hA.1, normalizationCylinderOutwardInwardTime]
  rfl

/-- The ordinary smooth extension from a free sheet to radial
coordinates on its nonzero-pivot overlap. -/
def normalizationRealBlowupFromFreeExtension (A : NormalizationCylinderFreeSheet) (p : F) (i : Fin 4) (w : E) : E :=
  Lb (normalizationRealBlowupAbsoluteCoordinates i (normalizationRealCylinderFromNative p A.base A.upper w))

set_option maxHeartbeats 12000000 in
theorem normalizationRealBlowupFromFree_transition_agrees (A : NormalizationCylinderFreeSheet) (p : F) (i : Fin 4)
    (w : E)
    (hw : w ∈ I.symm ⁻¹' (A.blowupChart.symm.trans (normalizationRealBlowupStandardChart p i)).source ∩ range I) :
    (I ∘ (A.blowupChart.symm.trans (normalizationRealBlowupStandardChart p i)) ∘ I.symm) w =
      normalizationRealBlowupFromFreeExtension A p i w ∧
      ContDiffAt ℝ ∞ (normalizationRealBlowupFromFreeExtension A p i) w := by
  let c := A.blowupChart
  let d := normalizationRealBlowupStandardChart p i
  let ca := normalizationComplexCylinderHalfChart A.base A.upper
  let x := ca.symm (I.symm w)
  obtain ⟨hT, hS, y, hy, hY⟩ := A.blowupChart_inverse (I.symm w) hw.1.1
  have hD : c.symm (I.symm w) ∈ d.source := hw.1.2
  rw [normalizationRealBlowupStandardChart_source, hy] at hD
  have h := (normalizationRealBlowupFree_mem_chart_iff p i x y hY).mp hD
  have hx : x ∈ ca.source := A.subset_chart hS
  have he : I (ca x) = w := by
    change I (ca (ca.symm (I.symm w))) = w
    rw [ca.right_inv hT, I.right_inv hw.2]
  have hCoord := normalizationRealCylinderFromNative_agrees p A.base A.upper x hx
  change normalizationRealCylinderFromNative p A.base A.upper (I (ca x)) = _ at hCoord
  rw [he] at hCoord
  have hPos := normalizationRealBlowupPartialChart_apply_free p i x y hY h.1 h.2
  refine ⟨?_, ?_⟩
  · change I (d (c.symm (I.symm w))) = _
    rw [hy, normalizationRealBlowupStandardChart_apply, hPos]
    unfold normalizationRealBlowupFromFreeExtension
    rw [hCoord]
  · have hF := normalizationRealCylinderFromNative_smooth p A.base A.upper x hx h.1
    change ContDiffAt ℝ ∞ (normalizationRealCylinderFromNative p A.base A.upper) (I (ca x)) at hF
    rw [he] at hF
    have hAbs := normalizationRealBlowupAbsoluteCoordinates_contDiffAt i _ (show
      (normalizationRealCylinderFromNative p A.base A.upper w).2 i ≠ 0 from by rw [hCoord]; exact h.2)
    exact Lb.contDiff.comp_contDiffAt w (hAbs.comp w hF)

theorem normalizationRealBlowupFromFree_transition_contDiffOn (A : NormalizationCylinderFreeSheet) (p : F) (i : Fin 4) :
    ContDiffOn ℝ ∞ (I ∘ (A.blowupChart.symm.trans (normalizationRealBlowupStandardChart p i)) ∘ I.symm)
      (I.symm ⁻¹' (A.blowupChart.symm.trans (normalizationRealBlowupStandardChart p i)).source ∩ range I) := by
  intro w hw
  have h := normalizationRealBlowupFromFree_transition_agrees A p i w hw
  exact h.2.contDiffWithinAt.congr (fun v hv => (normalizationRealBlowupFromFree_transition_agrees A p i v hv).1) h.1

end

end Uniruledness.AbelianCover
