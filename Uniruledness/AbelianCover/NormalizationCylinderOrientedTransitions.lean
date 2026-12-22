import Uniruledness.AbelianCover.NormalizationComplexCylinderHalfCharts
import Uniruledness.AbelianCover.PositiveJacobianAtlas

/-!
# Smooth oriented changes of cylinder coordinates and of the involution
-/

namespace Uniruledness.AbelianCover

open Set Function Filter Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev X := NormalizationComplexCylinder
private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev R := ℝ × V
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev L := normalizationCylinderHalfSpaceLinearEquiv

/-- Choose either the identity or the actual cylinder involution. -/
def normalizationComplexCylinderAction (reflect : Bool) : X → X :=
  if reflect then normalizationComplexCylinderReflection else id

def normalizationComplexCylinderBaseAction (reflect : Bool) : Z → Z :=
  if reflect then normalizationComplexConjugation else id

theorem normalizationComplexCylinderAction_continuous (reflect : Bool) :
    Continuous (normalizationComplexCylinderAction reflect) := by
  cases reflect
  · exact continuous_id
  · exact normalizationComplexCylinderReflection_continuous

theorem normalizationComplexCylinderAction_coordinates (reflect : Bool) (x : X) :
    (normalizationComplexCylinderAction reflect x).1 = normalizationComplexCylinderBaseAction reflect x.1 ∧
      (normalizationComplexCylinderAction reflect x).2.val = normalizationCylinderTimeSlope reflect * x.2.val := by
  cases reflect <;> simp [normalizationComplexCylinderAction, normalizationComplexCylinderBaseAction,
    normalizationComplexCylinderReflection, normalizationCylinderTimeSlope]

theorem normalizationCylinderSideLinear_symm_det (b : Bool) :
    (normalizationCylinderSideLinear b).symm.toLinearMap.det = normalizationCylinderTimeSlope b := by
  have h : (normalizationCylinderSideLinear b).toLinearMap.comp
      (normalizationCylinderSideLinear b).symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact (normalizationCylinderSideLinear b).apply_symm_apply v
  have hD := congrArg (fun M : V →ₗ[ℝ] V => M.det) h
  rw [LinearMap.det_comp, normalizationCylinderSideLinear_det, LinearMap.det_id] at hD
  cases b <;> simp [normalizationCylinderTimeSlope] at hD ⊢ <;> linarith

/-- The native complex-coordinate part of the cylinder action. -/
def normalizationCylinderBaseTransition (A B : NormalizationComplexAnalyticChart) (reflect : Bool) (v : V) : V :=
  B.chart (normalizationComplexCylinderBaseAction reflect (A.chart.symm v))

theorem normalizationCylinderBaseTransition_contDiffAt (A B : NormalizationComplexAnalyticChart) (reflect : Bool)
    (v : V) (hv : v ∈ A.chart.target) (hB : normalizationComplexCylinderBaseAction reflect (A.chart.symm v) ∈ B.chart.source) :
    ContDiffAt ℝ ∞ (normalizationCylinderBaseTransition A B reflect) v := by
  cases reflect
  · exact ((A.transition_analyticAt B v hv hB).restrictScalars (𝕜 := ℝ)).contDiffAt
  · exact (A.conjugation_real_analyticAt B v hv hB).contDiffAt

theorem normalizationCylinderBaseTransition_signed_det_pos (A B : NormalizationComplexAnalyticChart) (reflect : Bool)
    (v : V) (hv : v ∈ A.chart.target) (hB : normalizationComplexCylinderBaseAction reflect (A.chart.symm v) ∈ B.chart.source) :
    0 < normalizationCylinderTimeSlope reflect *
      (fderiv ℝ (normalizationCylinderBaseTransition A B reflect) v).toLinearMap.det := by
  cases reflect
  · change 0 < 1 * (fderiv ℝ (fun z => B.chart (A.chart.symm z)) v).toLinearMap.det
    rw [one_mul]
    exact A.real_transition_det_pos B v ⟨hv, hB⟩
  · change 0 < -1 * (fderiv ℝ (fun z => B.chart (normalizationComplexConjugation (A.chart.symm z))) v).toLinearMap.det
    exact mul_pos_of_neg_of_neg (by norm_num) (A.conjugation_real_det_neg B v hv hB)

/-- An ordinary smooth extension of the actual half-space transition,
including either choice of sign-orbit representative. -/
def normalizationCylinderActionTransition (A B : NormalizationComplexAnalyticChart)
    (a b reflect : Bool) (w : E) : E :=
  let u := L.symm w
  let t := normalizationCylinderOutwardTime a u.1
  let z := (normalizationCylinderSideLinear a).symm u.2
  L (normalizationCylinderInwardTime b (normalizationCylinderTimeSlope reflect * t),
    normalizationCylinderSideLinear b (normalizationCylinderBaseTransition A B reflect z))

/-- Domain of the actual half-space transition for the chosen action. -/
def normalizationCylinderActionTransitionDomain (A B : NormalizationComplexAnalyticChart)
    (a b reflect : Bool) : Set E :=
  {w | w ∈ range I ∧ I.symm w ∈ (normalizationComplexCylinderHalfChart A a).target ∧
     normalizationComplexCylinderAction reflect ((normalizationComplexCylinderHalfChart A a).symm (I.symm w)) ∈
       (normalizationComplexCylinderHalfChart B b).source}

/-- The ordinary formula agrees with the genuine half-space chart
change at every point of its actual domain. -/
theorem normalizationCylinderActionTransition_agrees (A B : NormalizationComplexAnalyticChart)
    (a b reflect : Bool) (w : E)
    (hw : w ∈ normalizationCylinderActionTransitionDomain A B a b reflect) :
    I (normalizationComplexCylinderHalfChart B b (normalizationComplexCylinderAction reflect
      ((normalizationComplexCylinderHalfChart A a).symm (I.symm w)))) =
      normalizationCylinderActionTransition A B a b reflect w := by
  let c := normalizationComplexCylinderHalfChart A a
  let x := c.symm (I.symm w)
  have hx : x ∈ c.source := c.map_target hw.2.1
  have hCoord : L (normalizationCylinderInwardTime a x.2.val, normalizationCylinderSideLinear a (A.chart x.1)) = w := by
    rw [← normalizationComplexCylinderHalfChart_apply A a x]
    change I (c (c.symm (I.symm w))) = w
    rw [c.right_inv hw.2.1, I.right_inv hw.1]
  have hInv : L.symm w = (normalizationCylinderInwardTime a x.2.val, normalizationCylinderSideLinear a (A.chart x.1)) :=
    (L.symm_apply_eq.mpr hCoord.symm)
  have hSrc := (normalizationComplexCylinderHalfChart_source A a x).mp hx
  have hAct := normalizationComplexCylinderAction_coordinates reflect x
  rw [normalizationComplexCylinderHalfChart_apply]
  unfold normalizationCylinderActionTransition
  rw [hInv]
  change L (normalizationCylinderInwardTime b (normalizationComplexCylinderAction reflect x).2.val,
    normalizationCylinderSideLinear b (B.chart (normalizationComplexCylinderAction reflect x).1)) =
      L (normalizationCylinderInwardTime b (normalizationCylinderTimeSlope reflect *
        normalizationCylinderOutwardTime a (normalizationCylinderInwardTime a x.2.val)),
        normalizationCylinderSideLinear b (B.chart (normalizationComplexCylinderBaseAction reflect
          (A.chart.symm ((normalizationCylinderSideLinear a).symm (normalizationCylinderSideLinear a (A.chart x.1)))))))
  rw [hAct.1, hAct.2, normalizationCylinderOutwardInwardTime, (normalizationCylinderSideLinear a).symm_apply_apply,
    A.chart.left_inv hSrc.1]

set_option maxHeartbeats 14000000 in
/-- Ordinary analytic transitions across the actual cylinder domain are
smooth and have positive real determinant even after conjugation
with time reversal. -/
theorem normalizationCylinderActionTransition_smooth_positive (A B : NormalizationComplexAnalyticChart)
    (a b reflect : Bool) (w : E)
    (hw : w ∈ normalizationCylinderActionTransitionDomain A B a b reflect) :
    ContDiffAt ℝ ∞ (normalizationCylinderActionTransition A B a b reflect) w ∧
      0 < (fderiv ℝ (normalizationCylinderActionTransition A B a b reflect) w).toLinearMap.det := by
  let c := normalizationComplexCylinderHalfChart A a
  let x := c.symm (I.symm w)
  let Ja := normalizationCylinderSideLinear a
  let Jb := normalizationCylinderSideLinear b
  let u := L.symm w
  let z := Ja.symm u.2
  let G := normalizationCylinderBaseTransition A B reflect
  let T (r : ℝ) := normalizationCylinderInwardTime b
    (normalizationCylinderTimeSlope reflect * normalizationCylinderOutwardTime a r)
  let C (v : V) := Jb (G (Ja.symm v))
  let Ψ (r : R) := (T r.1, C r.2)
  have hx := (normalizationComplexCylinderHalfChart_source A a x).mp (c.map_target hw.2.1)
  have hCoord : L (normalizationCylinderInwardTime a x.2.val, Ja (A.chart x.1)) = w := by
    rw [← normalizationComplexCylinderHalfChart_apply A a x]
    change I (c (c.symm (I.symm w))) = w
    rw [c.right_inv hw.2.1, I.right_inv hw.1]
  have hInv : u = (normalizationCylinderInwardTime a x.2.val, Ja (A.chart x.1)) :=
    L.symm_apply_eq.mpr hCoord.symm
  have hz : z = A.chart x.1 := by
    change Ja.symm u.2 = _
    rw [hInv, Ja.symm_apply_apply]
  have hAct := normalizationComplexCylinderAction_coordinates reflect x
  have hB : normalizationComplexCylinderBaseAction reflect (A.chart.symm z) ∈ B.chart.source := by
    rw [hz, A.chart.left_inv hx.1, ← hAct.1]
    exact ((normalizationComplexCylinderHalfChart_source B b _).mp hw.2.2).1
  have hZ : z ∈ A.chart.target := hz.symm ▸ A.chart.map_source hx.1
  have hG := normalizationCylinderBaseTransition_contDiffAt A B reflect z hZ hB
  have hC : ContDiffAt ℝ ∞ C u.2 :=
    Jb.contDiff.comp_contDiffAt u.2 (hG.comp u.2 Ja.symm.contDiff.contDiffAt)
  have hT : ContDiff ℝ ∞ T :=
    contDiff_const.add (contDiff_const.mul
      (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hPsi : ContDiffAt ℝ ∞ Ψ u :=
    (hT.contDiffAt.comp u contDiff_fst.contDiffAt).prodMk (hC.comp u contDiff_snd.contDiffAt)
  have hF : ContDiffAt ℝ ∞ (normalizationCylinderActionTransition A B a b reflect) w :=
    L.contDiff.comp_contDiffAt w (hPsi.comp w L.symm.contDiff.contDiffAt)
  refine ⟨hF, ?_⟩
  let s := normalizationCylinderTimeSlope b * normalizationCylinderTimeSlope reflect * normalizationCylinderTimeSlope a
  let Dt : ℝ →L[ℝ] ℝ := s • ContinuousLinearMap.id ℝ ℝ
  have hDt : HasFDerivAt T Dt u.1 := by
    have hAff (r : ℝ) : T r = Dt r + (1 - s) := by
      change normalizationCylinderInwardTime b
        (normalizationCylinderTimeSlope reflect * normalizationCylinderOutwardTime a r) = s * r + (1 - s)
      unfold normalizationCylinderInwardTime normalizationCylinderOutwardTime s
      ring
    exact (HasFDerivAt.add_const (1 - s) Dt.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hAff)
  let Dc := Jb.toContinuousLinearMap.comp ((fderiv ℝ G z).comp Ja.symm.toContinuousLinearMap)
  have hDc : HasFDerivAt C Dc u.2 :=
    Jb.hasFDerivAt.comp u.2 ((hG.differentiableAt (by simp)).hasFDerivAt.comp u.2 Ja.symm.hasFDerivAt)
  have hDpsi : HasFDerivAt Ψ (Dt.prodMap Dc) u :=
    (hDt.comp u (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt).prodMk
      (hDc.comp u (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt)
  have hD := (L.hasFDerivAt.comp w (hDpsi.comp w L.symm.hasFDerivAt)).fderiv
  change fderiv ℝ (normalizationCylinderActionTransition A B a b reflect) w = _ at hD
  rw [hD]
  change 0 < (L.toLinearMap.comp ((Dt.prodMap Dc).toLinearMap.comp L.symm.toLinearMap)).det
  rw [show (L.toLinearMap.comp ((Dt.prodMap Dc).toLinearMap.comp L.symm.toLinearMap)).det =
      (Dt.prodMap Dc).toLinearMap.det from LinearMap.det_conj _ L.toLinearEquiv]
  change 0 < (Dt.toLinearMap.prodMap Dc.toLinearMap).det
  rw [LinearMap.det_prodMap]
  have hDtDet : Dt.toLinearMap.det = s := by
    change (s • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = s
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  have hDcDet : Dc.toLinearMap.det =
      normalizationCylinderTimeSlope b * ((fderiv ℝ G z).toLinearMap.det * normalizationCylinderTimeSlope a) := by
    change (Jb.toLinearMap.comp ((fderiv ℝ G z).toLinearMap.comp Ja.symm.toLinearMap)).det = _
    rw [LinearMap.det_comp, LinearMap.det_comp, normalizationCylinderSideLinear_det, normalizationCylinderSideLinear_symm_det]
  rw [hDtDet, hDcDet]
  have hPos := normalizationCylinderBaseTransition_signed_det_pos A B reflect z hZ hB
  have hSimpl : s * (normalizationCylinderTimeSlope b *
      ((fderiv ℝ G z).toLinearMap.det * normalizationCylinderTimeSlope a)) =
      normalizationCylinderTimeSlope reflect * (fderiv ℝ G z).toLinearMap.det := by
    dsimp only [s]
    calc
      _ = normalizationCylinderTimeSlope b ^ 2 * normalizationCylinderTimeSlope a ^ 2 *
          (normalizationCylinderTimeSlope reflect * (fderiv ℝ G z).toLinearMap.det) := by ring
      _ = _ := by rw [normalizationCylinderTimeSlope_sq, normalizationCylinderTimeSlope_sq, one_mul, one_mul]
  rw [hSimpl]
  exact hPos

/-- At every actual cylinder overlap the ordinary transition formula
is smooth to all orders on a full ordinary neighborhood, even when
the anchor is a boundary point. -/
theorem normalizationCylinderActionTransition_eventually_smooth (A B : NormalizationComplexAnalyticChart)
    (a b reflect : Bool) (w : E)
    (hw : w ∈ normalizationCylinderActionTransitionDomain A B a b reflect) :
    ∀ᶠ v in 𝓝 w, ContDiffAt ℝ ∞ (normalizationCylinderActionTransition A B a b reflect) v := by
  let c := normalizationComplexCylinderHalfChart A a
  let x := c.symm (I.symm w)
  let Ja := normalizationCylinderSideLinear a
  let Jb := normalizationCylinderSideLinear b
  let z (v : E) := Ja.symm (L.symm v).2
  let G := normalizationCylinderBaseTransition A B reflect
  let T (r : ℝ) := normalizationCylinderInwardTime b
    (normalizationCylinderTimeSlope reflect * normalizationCylinderOutwardTime a r)
  have hx := (normalizationComplexCylinderHalfChart_source A a x).mp (c.map_target hw.2.1)
  have hCoord : L (normalizationCylinderInwardTime a x.2.val, Ja (A.chart x.1)) = w := by
    rw [← normalizationComplexCylinderHalfChart_apply A a x]
    change I (c (c.symm (I.symm w))) = w
    rw [c.right_inv hw.2.1, I.right_inv hw.1]
  have hInv : L.symm w = (normalizationCylinderInwardTime a x.2.val, Ja (A.chart x.1)) :=
    L.symm_apply_eq.mpr hCoord.symm
  have hz : z w = A.chart x.1 := by
    change Ja.symm (L.symm w).2 = _
    rw [hInv, Ja.symm_apply_apply]
  have hAct := normalizationComplexCylinderAction_coordinates reflect x
  have hB : normalizationComplexCylinderBaseAction reflect (A.chart.symm (z w)) ∈ B.chart.source := by
    rw [hz, A.chart.left_inv hx.1, ← hAct.1]
    exact ((normalizationComplexCylinderHalfChart_source B b _).mp hw.2.2).1
  have hZ : z w ∈ A.chart.target := hz.symm ▸ A.chart.map_source hx.1
  have hZdiff : ContDiff ℝ ∞ z := Ja.symm.contDiff.comp (contDiff_snd.comp L.symm.contDiff)
  have hAnear : ∀ᶠ v in 𝓝 w, z v ∈ A.chart.target :=
    hZdiff.continuous.continuousAt.eventually (A.chart.open_target.eventually_mem hZ)
  have hActCont : Continuous (normalizationComplexCylinderBaseAction reflect) := by
    cases reflect
    · exact continuous_id
    · exact normalizationComplexConjugation_continuous
  have hBnear : ∀ᶠ v in 𝓝 w, normalizationComplexCylinderBaseAction reflect (A.chart.symm (z v)) ∈ B.chart.source :=
    (hActCont.continuousAt.comp ((A.chart.symm.continuousAt hZ).comp hZdiff.continuous.continuousAt)).eventually
      (B.chart.open_source.eventually_mem hB)
  have hT : ContDiff ℝ ∞ T :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  filter_upwards [hAnear, hBnear] with v hvA hvB
  have hG := normalizationCylinderBaseTransition_contDiffAt A B reflect (z v) hvA hvB
  have hG' : ContDiffAt ℝ ∞ (fun s : E => Jb (G (z s))) v :=
    Jb.contDiff.comp_contDiffAt v (hG.comp v hZdiff.contDiffAt)
  have hT' : ContDiffAt ℝ ∞ (fun s : E => T (L.symm s).1) v :=
    hT.contDiffAt.comp v (contDiff_fst.contDiffAt.comp v L.symm.contDiff.contDiffAt)
  exact L.contDiff.comp_contDiffAt v (hT'.prodMk hG')


end

end Uniruledness.AbelianCover
