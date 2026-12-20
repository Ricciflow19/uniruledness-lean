import Uniruledness.AbelianCover.NormalizationCylinderOrientedTransitions
import Uniruledness.AbelianCover.NormalizationRealReflectionChartOrientation
import Uniruledness.AbelianCover.RealNormalBlowupRadialJacobian

/-!
# Smooth oriented changes from real reflection coordinates to native
cylinder charts
-/

namespace Uniruledness.AbelianCover

open Set Function Filter Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev B := U × U
private abbrev R := ℝ × V
private abbrev Y := NormalizationComplexCylinder
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev I := 𝓡∂ 7
private abbrev J := splitComplexCoordinateLinearEquiv
private abbrev L := normalizationCylinderHalfSpaceLinearEquiv
private abbrev Lb := normalizationBlowupHalfSpaceLinearEquiv

/-- The inverse split reflection chart changes to an arbitrary native
complex chart, optionally using the conjugate cylinder representative. -/
def normalizationRealCylinderNativeBaseTransition (p : F) (A : NormalizationComplexAnalyticChart)
    (reflect : Bool) (v : V) : V :=
  let C := normalizationRealReflectionChart p
  normalizationCylinderBaseTransition C.base A reflect (C.coordinates.symm (J.symm v))

set_option maxHeartbeats 10000000 in
/-- The real split chart's inverse contributes a positive Jacobian,
so the native base transition has precisely the expected conjugation sign. -/
theorem normalizationRealCylinderNativeBaseTransition_smooth_signed_positive
    (p : F) (A : NormalizationComplexAnalyticChart) (reflect : Bool) (v : V)
    (hTarget : J.symm v ∈ (normalizationRealReflectionChart p).ambientChart.target)
    (hSource : normalizationComplexCylinderBaseAction reflect
      ((normalizationRealReflectionChart p).ambientChart.symm (J.symm v)) ∈ A.chart.source) :
    ContDiffAt ℝ ∞ (normalizationRealCylinderNativeBaseTransition p A reflect) v ∧
      0 < normalizationCylinderTimeSlope reflect *
        (fderiv ℝ (normalizationRealCylinderNativeBaseTransition p A reflect) v).toLinearMap.det := by
  let C := normalizationRealReflectionChart p
  let z := J.symm v
  let u := C.coordinates.symm z
  let K := C.coordinates.symm ∘ J.symm
  let G := normalizationCylinderBaseTransition C.base A reflect
  have hZ : z ∈ C.coordinates.target := hTarget.1
  have hU : u ∈ C.base.chart.target := hTarget.2
  have hA : normalizationComplexCylinderBaseAction reflect (C.base.chart.symm u) ∈ A.chart.source := hSource
  have hG := normalizationCylinderBaseTransition_contDiffAt C.base A reflect u hU hA
  have hC := C.inverseSmooth.contDiffAt (C.coordinates.open_target.mem_nhds hZ)
  have hK : ContDiffAt ℝ ∞ K v := hC.comp v J.symm.contDiff.contDiffAt
  have hComp : ContDiffAt ℝ ∞ (G ∘ K) v := hG.comp v hK
  refine ⟨hComp, ?_⟩
  have hDer := ((hG.differentiableAt (by simp)).hasFDerivAt.comp v
    ((hC.differentiableAt (by simp)).hasFDerivAt.comp v J.symm.hasFDerivAt)).fderiv
  change fderiv ℝ (normalizationRealCylinderNativeBaseTransition p A reflect) v = _ at hDer
  rw [hDer]
  change 0 < normalizationCylinderTimeSlope reflect * ((fderiv ℝ G u).toLinearMap.comp
    (((fderiv ℝ C.coordinates.symm z).comp J.symm.toContinuousLinearMap).toLinearMap)).det
  rw [LinearMap.det_comp, ← mul_assoc]
  exact mul_pos (normalizationCylinderBaseTransition_signed_det_pos C.base A reflect u hU hA)
    (normalizationRealReflectionChart_inverseNative_det_pos p z hZ)

/-- Native oriented cylinder coordinates as a function of ordinary
split reflection coordinates already identified with the same
Euclidean model. -/
def normalizationRealCylinderNativeTransition (p : F) (A : NormalizationComplexAnalyticChart)
    (upper reflect : Bool) (w : E) : E :=
  let u := L.symm w
  L (normalizationCylinderInwardTime upper (normalizationCylinderTimeSlope reflect * u.1),
    normalizationCylinderSideLinear upper (normalizationRealCylinderNativeBaseTransition p A reflect u.2))

set_option maxHeartbeats 16000000 in
theorem normalizationRealCylinderNativeTransition_smooth_positive (p : F) (A : NormalizationComplexAnalyticChart)
    (upper reflect : Bool) (w : E)
    (hTarget : J.symm (L.symm w).2 ∈ (normalizationRealReflectionChart p).ambientChart.target)
    (hSource : normalizationComplexCylinderBaseAction reflect
      ((normalizationRealReflectionChart p).ambientChart.symm (J.symm (L.symm w).2)) ∈ A.chart.source) :
    ContDiffAt ℝ ∞ (normalizationRealCylinderNativeTransition p A upper reflect) w ∧
      0 < (fderiv ℝ (normalizationRealCylinderNativeTransition p A upper reflect) w).toLinearMap.det := by
  let u := L.symm w
  let G := normalizationRealCylinderNativeBaseTransition p A reflect
  let Jb := normalizationCylinderSideLinear upper
  let s := normalizationCylinderTimeSlope upper * normalizationCylinderTimeSlope reflect
  let T (r : ℝ) := normalizationCylinderInwardTime upper (normalizationCylinderTimeSlope reflect * r)
  let C (v : V) := Jb (G v)
  let Ψ (v : R) := (T v.1, C v.2)
  have hG := normalizationRealCylinderNativeBaseTransition_smooth_signed_positive p A reflect u.2 hTarget hSource
  have hC : ContDiffAt ℝ ∞ C u.2 := Jb.contDiff.comp_contDiffAt u.2 hG.1
  have hT : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_id))
  have hPsi : ContDiffAt ℝ ∞ Ψ u :=
    (hT.contDiffAt.comp u contDiff_fst.contDiffAt).prodMk (hC.comp u contDiff_snd.contDiffAt)
  refine ⟨L.contDiff.comp_contDiffAt w (hPsi.comp w L.symm.contDiff.contDiffAt), ?_⟩
  let Dt : ℝ →L[ℝ] ℝ := s • ContinuousLinearMap.id ℝ ℝ
  have hDt : HasFDerivAt T Dt u.1 := by
    have hAff (r : ℝ) : T r = Dt r + 1 := by
      change normalizationCylinderInwardTime upper (normalizationCylinderTimeSlope reflect * r) = s * r + 1
      unfold normalizationCylinderInwardTime s
      ring
    exact (HasFDerivAt.add_const 1 Dt.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall hAff)
  let Dc := Jb.toContinuousLinearMap.comp (fderiv ℝ G u.2)
  have hDc : HasFDerivAt C Dc u.2 := Jb.hasFDerivAt.comp u.2 (hG.1.differentiableAt (by simp)).hasFDerivAt
  have hDer : HasFDerivAt Ψ (Dt.prodMap Dc) u :=
    (hDt.comp u (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt).prodMk
      (hDc.comp u (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt)
  have hD := (L.hasFDerivAt.comp w (hDer.comp w L.symm.hasFDerivAt)).fderiv
  change fderiv ℝ (normalizationRealCylinderNativeTransition p A upper reflect) w = _ at hD
  rw [hD]
  change 0 < (L.toLinearMap.comp ((Dt.prodMap Dc).toLinearMap.comp L.symm.toLinearMap)).det
  rw [show (L.toLinearMap.comp ((Dt.prodMap Dc).toLinearMap.comp L.symm.toLinearMap)).det =
      (Dt.prodMap Dc).toLinearMap.det from LinearMap.det_conj _ L.toLinearEquiv]
  change 0 < (Dt.toLinearMap.prodMap Dc.toLinearMap).det
  rw [LinearMap.det_prodMap]
  have hDtDet : Dt.toLinearMap.det = s := by
    change (s • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = s
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  have hDcDet : Dc.toLinearMap.det = normalizationCylinderTimeSlope upper * (fderiv ℝ G u.2).toLinearMap.det := by
    change (Jb.toLinearMap.comp (fderiv ℝ G u.2).toLinearMap).det = _
    rw [LinearMap.det_comp, normalizationCylinderSideLinear_det]
  rw [hDtDet, hDcDet]
  have hSimpl : s * (normalizationCylinderTimeSlope upper * (fderiv ℝ G u.2).toLinearMap.det) =
      normalizationCylinderTimeSlope reflect * (fderiv ℝ G u.2).toLinearMap.det := by
    dsimp [s]
    calc
      _ = normalizationCylinderTimeSlope upper ^ 2 *
          (normalizationCylinderTimeSlope reflect * (fderiv ℝ G u.2).toLinearMap.det) := by ring
      _ = _ := by rw [normalizationCylinderTimeSlope_sq, one_mul]
  rw [hSimpl]
  exact hG.2

/-- Agreement with the original cylinder charts on the actual
reflection chart, with optional reflection of the representative. -/
theorem normalizationRealCylinderNativeTransition_agrees (p : F) (A : NormalizationComplexAnalyticChart)
    (upper reflect : Bool) (x : Y)
    (hx : x ∈ (normalizationComplexCylinderReflectionChart p).source) :
    normalizationRealCylinderNativeTransition p A upper reflect
      (Lb (x.2.val, (normalizationRealReflectionChart p).ambientChart x.1)) =
      I (normalizationComplexCylinderHalfChart A upper (normalizationComplexCylinderAction reflect x)) := by
  let C := normalizationRealReflectionChart p
  let z := C.ambientChart x.1
  have hRaw : L.symm (Lb (x.2.val, z)) = (x.2.val, J z) := by
    change L.symm (L (x.2.val, J z)) = _
    rw [L.symm_apply_apply]
  have hSrc : x.1 ∈ C.ambientChart.source := ((normalizationComplexCylinderReflectionChart_source p x).mp hx).1
  have hCZ : C.coordinates.symm z = C.base.chart x.1 := C.coordinates.left_inv hSrc.2
  have hBack : C.base.chart.symm (C.coordinates.symm z) = x.1 := by
    rw [hCZ, C.base.chart.left_inv hSrc.1]
  have hAct := normalizationComplexCylinderAction_coordinates reflect x
  unfold normalizationRealCylinderNativeTransition
  rw [hRaw, normalizationComplexCylinderHalfChart_apply, hAct.1, hAct.2]
  change L (normalizationCylinderInwardTime upper (normalizationCylinderTimeSlope reflect * x.2.val),
    normalizationCylinderSideLinear upper (A.chart (normalizationComplexCylinderBaseAction reflect
      (C.base.chart.symm (C.coordinates.symm (J.symm (J z))))))) =
      L (normalizationCylinderInwardTime upper (normalizationCylinderTimeSlope reflect * x.2.val),
        normalizationCylinderSideLinear upper (A.chart (normalizationComplexCylinderBaseAction reflect x.1)))
  rw [J.symm_apply_apply, hBack]

end

end Uniruledness.AbelianCover
