import Uniruledness.AbelianCover.NormalizationCylinderHalfSpaceModels
import Uniruledness.AbelianCover.NormalizationConjugationOrientation

/-!
# Positively oriented candidate half-space charts of the compact cylinder

At the positive endpoint both the time coordinate and the complex
coordinate orientation are reversed.
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev X := NormalizationComplexCylinder
private abbrev V := Fin 3 → ℂ
private abbrev R := ℝ × V
private abbrev H := {r : R // 0 ≤ r.1}
private abbrev H7 := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7

/-- The slope of the inward time coordinate at the chosen cylinder end. -/
def normalizationCylinderTimeSlope (upper : Bool) : ℝ :=
  if upper then -1 else 1

@[simp] theorem normalizationCylinderTimeSlope_sq (upper : Bool) :
    normalizationCylinderTimeSlope upper ^ 2 = 1 := by cases upper <;> norm_num [normalizationCylinderTimeSlope]

/-- The inward time coordinate on the chosen half-space chart. -/
def normalizationCylinderInwardTime (upper : Bool) (t : ℝ) : ℝ :=
  1 + normalizationCylinderTimeSlope upper * t

/-- The inverse temporal coordinate in the original symmetric cylinder. -/
def normalizationCylinderOutwardTime (upper : Bool) (r : ℝ) : ℝ :=
  normalizationCylinderTimeSlope upper * (r - 1)

@[simp] theorem normalizationCylinderOutwardInwardTime (upper : Bool) (t : ℝ) :
    normalizationCylinderOutwardTime upper (normalizationCylinderInwardTime upper t) = t := by
  cases upper <;> simp [normalizationCylinderOutwardTime, normalizationCylinderInwardTime, normalizationCylinderTimeSlope]

@[simp] theorem normalizationCylinderInwardOutwardTime (upper : Bool) (r : ℝ) :
    normalizationCylinderInwardTime upper (normalizationCylinderOutwardTime upper r) = r := by
  cases upper <;> simp [normalizationCylinderOutwardTime, normalizationCylinderInwardTime, normalizationCylinderTimeSlope]

theorem normalizationCylinderInwardTime_mem (upper : Bool) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    normalizationCylinderInwardTime upper t ∈ Icc (0 : ℝ) 2 := by
  cases upper <;> simp only [normalizationCylinderInwardTime, normalizationCylinderTimeSlope, Bool.false_eq_true,
    if_false, if_true, one_mul, neg_one_mul] <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

theorem normalizationCylinderOutwardTime_mem (upper : Bool) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 2) :
    normalizationCylinderOutwardTime upper r ∈ Icc (-1 : ℝ) 1 := by
  cases upper <;> simp only [normalizationCylinderOutwardTime, normalizationCylinderTimeSlope, Bool.false_eq_true,
    if_false, if_true, one_mul, neg_one_mul] <;> exact ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩

/-- Complex conjugation of the affine model at the upper time end,
so that the two time-end chart orientations agree. -/
def normalizationCylinderSideLinear (upper : Bool) : V ≃L[ℝ] V :=
  if upper then complexCoordinateConjugationL (Fin 3) else ContinuousLinearEquiv.refl ℝ V

theorem normalizationCylinderSideLinear_det (upper : Bool) :
    (normalizationCylinderSideLinear upper).toLinearMap.det = normalizationCylinderTimeSlope upper := by
  cases upper
  · change (LinearMap.id : V →ₗ[ℝ] V).det = 1
    simp
  · exact complexCoordinateConjugationL_det

/-- The actual cylinder chart straightens time and applies the native
complex chart, with the upper-end conjugation. -/
def normalizationComplexCylinderRawHalfChart (A : NormalizationComplexAnalyticChart) (upper : Bool) :
    OpenPartialHomeomorph X H := by
  classical
  let J := normalizationCylinderSideLinear upper
  let r := normalizationCylinderInwardTime upper
  let t := normalizationCylinderOutwardTime upper
  let S : Set X := Prod.fst ⁻¹' A.chart.source ∩ (fun x : X => r x.2.val) ⁻¹' Iio (2 : ℝ)
  let T : Set H := (fun w : H => w.val.1) ⁻¹' Iio (2 : ℝ) ∩
    (fun w : H => J.symm w.val.2) ⁻¹' A.chart.target
  let f (x : X) : H := ⟨(r x.2.val, J (A.chart x.1)), (normalizationCylinderInwardTime_mem upper _ x.2.property).1⟩
  let g (w : H) : X := (A.chart.symm (J.symm w.val.2),
    if ht : w.val.1 ≤ 2 then ⟨t w.val.1, normalizationCylinderOutwardTime_mem upper _ ⟨w.property, ht⟩⟩ else ⟨0, by norm_num⟩)
  have hG (w : H) (hw : w ∈ T) : (g w).2.val = t w.val.1 := by
    have hLt : w.val.1 < 2 := hw.1
    simp only [g, dite_eq_left (le_of_lt hLt)]
  have hRT (x : ℝ) : r (t x) = x := normalizationCylinderInwardOutwardTime upper x
  have hR : Continuous r := continuous_const.add (continuous_const.mul continuous_id)
  have hT : Continuous t := continuous_const.mul (continuous_id.sub continuous_const)
  refine
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := (A.chart.open_source.preimage continuous_fst).inter
        (isOpen_Iio.preimage (hR.comp (continuous_subtype_val.comp continuous_snd)))
      open_target := (isOpen_Iio.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (A.chart.open_target.preimage (J.symm.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    exact ⟨hx.2, by change J.symm (J (A.chart x.1)) ∈ A.chart.target; rw [J.symm_apply_apply]; exact A.chart.map_source hx.1⟩
  · intro w hw
    refine ⟨A.chart.map_target hw.2, ?_⟩
    change r (g w).2.val < 2
    rw [hG w hw, hRT]
    exact hw.1
  · intro x hx
    have hF : f x ∈ T := ⟨hx.2, by change J.symm (J (A.chart x.1)) ∈ A.chart.target; rw [J.symm_apply_apply]; exact A.chart.map_source hx.1⟩
    apply Prod.ext
    · change A.chart.symm (J.symm (J (A.chart x.1))) = x.1
      rw [J.symm_apply_apply, A.chart.left_inv hx.1]
    · apply Subtype.ext
      change (g (f x)).2.val = x.2.val
      rw [hG _ hF]
      exact normalizationCylinderOutwardInwardTime upper x.2.val
  · intro w hw
    apply Subtype.ext
    change (r (g w).2.val, J (A.chart (A.chart.symm (J.symm w.val.2)))) = w.val
    rw [hG w hw, A.chart.right_inv hw.2, J.apply_symm_apply, hRT]
  · have hBase : ContinuousOn (fun x : X => A.chart x.1) S :=
      A.chart.continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx.1)
    have hCont : ContinuousOn (fun x : X => (f x).val) S :=
      (hR.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.prodMk (J.continuous.comp_continuousOn hBase)
    exact Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr hCont
  · have hBase : ContinuousOn (fun w : H => (g w).1) T :=
      A.chart.symm.continuousOn.comp
        (J.symm.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn (fun _ hw => hw.2)
    have hTime : ContinuousOn (fun w : H => (g w).2.val) T :=
      ((hT.comp (continuous_fst.comp continuous_subtype_val)).continuousOn).congr (fun w hw => hG w hw)
    have hSub : ContinuousOn (fun w : H => (g w).2) T :=
      Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr hTime
    exact hBase.prodMk hSub

/-- The standard Euclidean half-space chart of the actual cylinder. -/
def normalizationComplexCylinderHalfChart (A : NormalizationComplexAnalyticChart) (upper : Bool) :
    OpenPartialHomeomorph X H7 :=
  (normalizationComplexCylinderRawHalfChart A upper).trans normalizationCylinderHalfSpaceHomeomorph.toOpenPartialHomeomorph

theorem normalizationComplexCylinderHalfChart_source (A : NormalizationComplexAnalyticChart) (upper : Bool) (x : X) :
    x ∈ (normalizationComplexCylinderHalfChart A upper).source ↔
      x.1 ∈ A.chart.source ∧ normalizationCylinderInwardTime upper x.2.val < 2 := by
  change ((x.1 ∈ A.chart.source ∧ normalizationCylinderInwardTime upper x.2.val < 2) ∧ True) ↔ _
  tauto

theorem normalizationComplexCylinderHalfChart_apply (A : NormalizationComplexAnalyticChart) (upper : Bool) (x : X) :
    I (normalizationComplexCylinderHalfChart A upper x) =
      normalizationCylinderHalfSpaceLinearEquiv
        (normalizationCylinderInwardTime upper x.2.val, normalizationCylinderSideLinear upper (A.chart x.1)) := rfl

/-- Every cylinder point, including the endpoints, is covered by one
of its actual oriented candidate half-space charts. -/
theorem normalizationComplexCylinderHalfChart_cover (x : X) :
    ∃ (A : NormalizationComplexAnalyticChart) (upper : Bool),
      x ∈ (normalizationComplexCylinderHalfChart A upper).source := by
  obtain ⟨A, hA⟩ := normalizationComplexPoint_has_analyticChart x.1
  by_cases h : x.2.val < 1
  · exact ⟨A, false, (normalizationComplexCylinderHalfChart_source A false x).mpr
      ⟨hA, by simp only [normalizationCylinderInwardTime, normalizationCylinderTimeSlope, Bool.false_eq_true, if_false, one_mul]; linarith⟩⟩
  · have ht : x.2.val = 1 := le_antisymm x.2.property.2 (le_of_not_gt h)
    exact ⟨A, true, (normalizationComplexCylinderHalfChart_source A true x).mpr
      ⟨hA, by norm_num [normalizationCylinderInwardTime, normalizationCylinderTimeSlope, ht]⟩⟩

end

end Uniruledness.AbelianCover
