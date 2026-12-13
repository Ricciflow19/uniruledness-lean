import Uniruledness.AbelianCover.CoordinateTwoFormPoincare

/-!
# Relative homotopy of closed two-forms along a linear contraction
-/

namespace Uniruledness.AbelianCover

open MeasureTheory Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ
private abbrev Ω := E →L[ℝ] ℝ
private abbrev End := E →L[ℝ] E

attribute [local instance 1001] NormedAddCommGroup.toSeminormedAddCommGroup NormedSpace.toModule

local instance relativeCovectorOperatorTopology : TopologicalSpace (E →L[ℝ] Ω (E := E)) :=
  ContinuousLinearMap.topologicalSpace

local instance relativeCovectorOperatorNorm : NormedAddCommGroup (E →L[ℝ] Ω (E := E)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private abbrev direction (Q : End (E := E)) := ContinuousLinearMap.id ℝ E - Q

/-- The linear homotopy from `Q` to the identity. -/
def coordinateLinearHomotopy (Q : End (E := E)) (t : ℝ) : End (E := E) :=
  Q + t • direction Q

private abbrev curve (Q : End (E := E)) (x : E) (t : ℝ) :=
  coordinateLinearHomotopy Q t x

private theorem curve_eq (Q : End (E := E)) (x : E) (t : ℝ) :
    curve Q x t = Q x + t • direction Q x := rfl

private def precomp (L : End (E := E)) : Ω (E := E) →L[ℝ] Ω (E := E) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip L

private theorem precomp_apply (L : End (E := E)) (p : Ω (E := E)) :
    precomp L p = p.comp L := rfl

private def integrand (Q : End (E := E)) (η : E → Form (E := E) 2) (x : E) (t : ℝ) : Ω (E := E) :=
  (precomp (coordinateLinearHomotopy Q t)) (coordinateTwoFormInsert (η (curve Q x t)) (direction Q x))

/-- Integrate the contraction of a two-form along the linear homotopy. -/
def coordinateRelativeTwoFormPrimitive (Q : End (E := E)) (η : E → Form (E := E) 2) (x : E) : Ω (E := E) :=
  ∫ t in (0 : ℝ)..1, integrand Q η x t

set_option backward.isDefEq.respectTransparency false in
private theorem integrand_contDiffOn (Q : End (E := E)) {U : Set E} {r : ℕ∞}
    {η : E → Form (E := E) 2} (hη : ContDiffOn ℝ r η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, curve Q x t ∈ U) :
    ContDiffOn ℝ r (Function.uncurry (integrand Q η)) (U ×ˢ Icc (0 : ℝ) 1) := by
  let D := U ×ˢ Icc (0 : ℝ) 1
  have hR : ContDiffOn ℝ r (fun p : E × ℝ => coordinateLinearHomotopy Q p.2) D :=
    contDiffOn_const.add (contDiffOn_snd.smul contDiffOn_const)
  have hCurve : ContDiffOn ℝ r (fun p : E × ℝ => curve Q p.1 p.2) D :=
    hR.clm_apply contDiffOn_fst
  have hMap : MapsTo (fun p : E × ℝ => curve Q p.1 p.2) D U :=
    fun p hp => hStar p.1 hp.1 p.2 hp.2
  let L := coordinateTwoFormInsert (E := E)
  have hIns : ContDiffOn ℝ r (fun p : E × ℝ => L (η (curve Q p.1 p.2))) D :=
    L.contDiff.comp_contDiffOn (hη.comp hCurve hMap)
  change ContDiffOn ℝ r (fun p : E × ℝ =>
    (L (η (curve Q p.1 p.2)) (direction Q p.1)).comp (coordinateLinearHomotopy Q p.2)) D
  exact (hIns.clm_apply ((direction Q).contDiff.comp_contDiffOn contDiffOn_fst)).clm_comp hR

/-- Smoothness of the relative primitive on an open set stable under the homotopy. -/
theorem coordinateRelativeTwoFormPrimitive_contDiffOn (Q : End (E := E)) {U : Set E} {r : ℕ∞}
    {η : E → Form (E := E) 2} (hU : IsOpen U) (hη : ContDiffOn ℝ r η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, curve Q x t ∈ U) :
    ContDiffOn ℝ r (coordinateRelativeTwoFormPrimitive Q η) U := by
  apply ContDiffOn.parametric_intervalIntegral hU
  rw [uIcc_of_le zero_le_one]
  exact integrand_contDiffOn Q hη hStar

/-- The value of the relative primitive is the integral of the two-form
along the homotopy, evaluated on its velocity and the transported vector. -/
theorem coordinateRelativeTwoFormPrimitive_apply (Q : End (E := E)) {U : Set E}
    {η : E → Form (E := E) 2} (hη : ContDiffOn ℝ 0 η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, coordinateLinearHomotopy Q t x ∈ U)
    {x : E} (hx : x ∈ U) (v : E) :
    coordinateRelativeTwoFormPrimitive Q η x v =
      ∫ t in (0 : ℝ)..1, η (coordinateLinearHomotopy Q t x)
        ![direction Q x, coordinateLinearHomotopy Q t v] := by
  have hD : ContinuousOn (integrand Q η x) (Icc (0 : ℝ) 1) :=
    (integrand_contDiffOn Q hη hStar).continuousOn.uncurry_left x hx
  unfold coordinateRelativeTwoFormPrimitive
  rw [ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable_of_Icc zero_le_one) v]
  simp only [integrand, precomp_apply, ContinuousLinearMap.comp_apply, coordinateTwoFormInsert_apply]

private def derivative (Q : End (E := E)) (η : E → Form (E := E) 2) (x : E) (t : ℝ) :
    E →L[ℝ] Ω (E := E) :=
  let R := coordinateLinearHomotopy Q t
  let L := coordinateTwoFormInsert (E := E)
  let y := R x
  (precomp R).comp (((ContinuousLinearMap.apply ℝ (Ω (E := E)) (direction Q x)).comp
    (L.comp ((fderiv ℝ η y).comp R))) + (L (η y)).comp (direction Q))

set_option backward.isDefEq.respectTransparency false in
private theorem integrand_hasFDerivAt (Q : End (E := E)) (η : E → Form (E := E) 2) (x : E) (t : ℝ)
    (hη : DifferentiableAt ℝ η (curve Q x t)) :
    HasFDerivAt (fun y => integrand Q η y t) (derivative Q η x t) x := by
  let R := coordinateLinearHomotopy Q t
  have h := hη.hasFDerivAt.comp x R.hasFDerivAt
  have hI := coordinateTwoFormInsert.hasFDerivAt.comp x h
  have hB := hI.clm_apply (direction Q).hasFDerivAt
  have hh := (precomp R).hasFDerivAt.comp x hB
  change HasFDerivAt (fun y => integrand Q η y t) _ x at hh
  convert hh using 1
  ext u v
  simp only [derivative, precomp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, _root_.add_apply, Function.comp_apply, R]
  exact add_comm _ _

private theorem derivative_apply (Q : End (E := E)) (η : E → Form (E := E) 2)
    (x u v : E) (t : ℝ) :
    let R := coordinateLinearHomotopy Q t
    derivative Q η x t u v =
      fderiv ℝ η (R x) (R u) ![direction Q x, R v] + η (R x) ![direction Q u, R v] := by
  simp only [derivative, precomp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    _root_.add_apply, coordinateTwoFormInsert_apply]

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem derivative_continuousOn (Q : End (E := E)) {U : Set E}
    {η : E → Form (E := E) 2} (hU : IsOpen U) (hη : ContDiffOn ℝ 1 η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, curve Q x t ∈ U) :
    ContinuousOn (Function.uncurry (derivative Q η)) (U ×ˢ Icc (0 : ℝ) 1) := by
  let V := U ×ˢ Icc (0 : ℝ) 1
  let R (p : E × ℝ) := coordinateLinearHomotopy Q p.2
  let L := coordinateTwoFormInsert (E := E)
  let Y (p : E × ℝ) := R p p.1
  have hR : Continuous R := continuous_const.add (continuous_snd.smul continuous_const)
  have hY : Continuous Y := hR.clm_apply continuous_fst
  have hMap : MapsTo Y V U := fun p hp => hStar p.1 hp.1 p.2 hp.2
  have hA : ContinuousOn (fun p => L (η (Y p))) V :=
    L.continuous.comp_continuousOn (hη.continuousOn.comp hY.continuousOn hMap)
  have hF : ContinuousOn (fun p => fderiv ℝ η (Y p)) V :=
    (hη.continuousOn_fderiv_of_isOpen hU le_rfl).comp hY.continuousOn hMap
  have hD : ContinuousOn (fun p => L.comp ((fderiv ℝ η (Y p)).comp (R p))) V :=
    continuousOn_const.clm_comp (hF.clm_comp hR.continuousOn)
  have hEval : ContinuousOn (fun p : E × ℝ => ContinuousLinearMap.apply ℝ (Ω (E := E)) (direction Q p.1)) V :=
    ((ContinuousLinearMap.apply ℝ (Ω (E := E))).continuous.comp
      ((direction Q).continuous.comp continuous_fst)).continuousOn
  have hP : ContinuousOn (fun p => precomp (R p)) V :=
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous.comp hR).continuousOn
  exact hP.clm_comp ((hEval.clm_comp hD).add (hA.clm_comp continuousOn_const))

set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem primitive_hasFDerivAt (Q : End (E := E)) {U : Set E}
    {η : E → Form (E := E) 2} (hU : IsOpen U) (hη : ContDiffOn ℝ 1 η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, curve Q x t ∈ U) {x : E} (hx : x ∈ U) :
    HasFDerivAt (coordinateRelativeTwoFormPrimitive Q η)
      (∫ t in (0 : ℝ)..1, derivative Q η x t) x := by
  have hDiff (y : E) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasFDerivAt (fun z => integrand Q η z t) (derivative Q η y t) y :=
    integrand_hasFDerivAt Q η y t
      ((hη.contDiffAt (hU.mem_nhds (hStar y hy t ht))).differentiableAt one_ne_zero)
  have hCont (y : E) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ (fun z => integrand Q η z t) y = derivative Q η y t :=
    (hDiff y hy t ht).fderiv
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hU.mem_nhds hx) (a := 0) (b := 1) (f := integrand Q η) (𝕜 := ℝ)
    (by rw [uIcc_of_le zero_le_one]; exact (integrand_contDiffOn Q hη hStar).continuousOn)
    (fun t ht y hy => (hDiff y hy t (by simpa only [uIcc_of_le zero_le_one] using ht)).differentiableAt.differentiableWithinAt)
    (by
      rw [uIcc_of_le zero_le_one]
      exact (derivative_continuousOn Q hU hη hStar).congr (fun p hp => hCont p.1 hp.1 p.2 hp.2))
  have hEq : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun z => integrand Q η z t) x) =
      ∫ t in (0 : ℝ)..1, derivative Q η x t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hCont x hx t (by simpa only [uIcc_of_le zero_le_one] using ht)
  exact hEq ▸ h

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior derivative of the relative primitive is the difference
between the original two-form and its pullback by the linear contraction. -/
theorem extDeriv_coordinateRelativeTwoFormPrimitive_eqOn
    (Q : End (E := E)) {U : Set E} {η : E → Form (E := E) 2}
    (hU : IsOpen U) (hη : ContDiffOn ℝ 1 η U)
    (hStar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, coordinateLinearHomotopy Q t x ∈ U)
    (hClosed : ∀ x ∈ U, extDeriv η x = 0) :
    EqOn (extDeriv (fun x => ofSubsingleton ℝ E ℝ 0 (coordinateRelativeTwoFormPrimitive Q η x)))
      (fun x => η x - (η (Q x)).compContinuousLinearMap Q) U := by
  intro x hx
  ext w
  let u := w 0
  let v := w 1
  have hw : w = ![u, v] := by funext i; fin_cases i <;> rfl
  rw [hw, extDeriv_covector_apply _ (primitive_hasFDerivAt Q hU hη hStar hx)]
  let D := derivative Q η x
  have hDC : ContinuousOn D (Icc (0 : ℝ) 1) := (derivative_continuousOn Q hU hη hStar).uncurry_left x hx
  have hDI : IntervalIntegrable D volume 0 1 := hDC.intervalIntegrable_of_Icc zero_le_one
  have hEval (y : E) : IntervalIntegrable (fun t => D t y) volume 0 1 :=
    (hDC.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hEval₂ (y z : E) : IntervalIntegrable (fun t => D t y z) volume 0 1 :=
    ((hDC.clm_apply continuousOn_const).clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  change (∫ t in (0 : ℝ)..1, D t) u v - (∫ t in (0 : ℝ)..1, D t) v u = _
  rw [ContinuousLinearMap.intervalIntegral_apply hDI u, ContinuousLinearMap.intervalIntegral_apply hDI v,
    ContinuousLinearMap.intervalIntegral_apply (hEval u) v, ContinuousLinearMap.intervalIntegral_apply (hEval v) u,
    ← intervalIntegral.integral_sub (hEval₂ u v) (hEval₂ v u)]
  let R (t : ℝ) := coordinateLinearHomotopy Q t
  let A (t : ℝ) := η (R t x) ![R t u, R t v]
  have hCurve (y : E) (t : ℝ) : HasDerivAt (fun t => R t y) (direction Q y) t := by
    have h := ((hasDerivAt_id t).smul_const (direction Q y)).const_add (Q y)
    simpa only [R, curve_eq, id_eq, one_smul] using h
  have hDeriv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt A (D t u v - D t v u) t := by
    have hY := hStar x hx t (by simpa only [uIcc_of_le zero_le_one] using ht)
    have hDiff := (hη.contDiffAt (hU.mem_nhds hY)).differentiableAt one_ne_zero
    have hηD := hDiff.hasFDerivAt.comp_hasDerivAt t (hCurve x t)
    have hL := (coordinateTwoFormInsert (E := E)).hasFDerivAt.comp_hasDerivAt t hηD
    have hVal := (hL.clm_apply (hCurve u t)).clm_apply (hCurve v t)
    have hVal' : HasDerivAt A _ t := hVal.congr_of_eventuallyEq
      (Eventually.of_forall fun a => (coordinateTwoFormInsert_apply (η (R a x)) (R a u) (R a v)).symm)
    convert hVal' using 1
    simp only [D, derivative_apply, _root_.add_apply, Function.comp_apply,
      coordinateTwoFormInsert_apply]
    rw [coordinateTwoForm_swap (η (R t x)) (R t u) (direction Q v)]
    have hD := coordinateTwoForm_closed_fderiv η (R t x) (R t u) (R t v) (direction Q x) hDiff (hClosed _ hY)
    linear_combination hD
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv ((hEval₂ u v).sub (hEval₂ v u))]
  have h₀ : R 0 = Q := by simp [R, coordinateLinearHomotopy]
  have h₁ : R 1 = ContinuousLinearMap.id ℝ E := by
    simp only [R, coordinateLinearHomotopy, direction, one_smul]
    abel
  unfold A
  rw [h₀, h₁]
  simp only [ContinuousLinearMap.id_apply, ContinuousAlternatingMap.sub_apply,
    compContinuousLinearMap_apply]
  congr 2
  funext i
  fin_cases i <;> rfl

end

end Uniruledness.AbelianCover
