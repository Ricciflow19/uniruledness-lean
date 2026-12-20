import Uniruledness.AbelianCover.NormalizationRealCylinderReflection

/-!
# Genuine smooth local transitions of the normalization cylinder blow-up
-/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev B := ℝ × (U × U)

/-- The divided homogeneous normal coordinate is smooth on the open
preimage of the ordinary cylinder overlap, including at zero radius. -/
theorem normalizationRealBlowupDividedNormal_contDiffAt (p q : F) (i : Fin 4) (w : B)
    (hw : realNormalBlowupAmbientPoint i w ∈ normalizationRealCylinderTransitionDomain p q) :
    ContDiffAt ℝ ∞ (realNormalBlowupDividedNormal (normalizationRealCylinderTransition p q) i) w := by
  let G := normalizationRealCylinderTransition p q
  by_cases hr : w.1 = 0
  · have hW : w = (0, w.2.1, w.2.2) := Prod.ext hr rfl
    have hAmbient : (w.2.1, (0 : V)) ∈ normalizationRealCylinderTransitionDomain p q := by
      simpa [realNormalBlowupAmbientPoint, hr] using hw
    have hG : ∀ᶠ v in 𝓝 ((w.2.1, 0) : U × V), ContDiffAt ℝ ∞ G v :=
      ((normalizationRealCylinderTransitionDomain_isOpen p q).eventually_mem hAmbient).mono
        (fun v hv => normalizationRealCylinderTransition_contDiffAt p q v hv)
    have hx := (normalizationRealCylinderTransition_zero_mem_iff p q w.2.1).mp hAmbient
    have hZero : ∀ᶠ x in 𝓝 w.2.1, (G (x, 0)).2 = 0 := by
      filter_upwards [((normalizationRealReflectionChart p).fixedChart.symm.trans
        (normalizationRealReflectionChart q).fixedChart).open_source.eventually_mem hx] with x hx'
      exact congrArg Prod.snd (normalizationRealCylinderTransition_zero p q x hx')
    have h := (realNormalBlowupDividedNormal_eventually_smooth_zero G i w.2.1 w.2.2 hG hZero).self_of_nhds.1
    exact hW.symm ▸ h
  · exact realNormalBlowupDividedNormal_contDiffAt_nonzero G i w hr
      (normalizationRealCylinderTransition_contDiffAt p q _ hw)

/-- The actual domain on which the target projective pivot is valid,
with signed radial coordinate allowed for the smooth extension. -/
def normalizationRealBlowupTransitionDomain (p q : F) (i j : Fin 4) : Set B :=
  {w | realNormalBlowupAmbientPoint i w ∈ normalizationRealCylinderTransitionDomain p q ∧
    realNormalBlowupDividedNormal (normalizationRealCylinderTransition p q) i w j ≠ 0}

theorem normalizationRealBlowupTransitionDomain_isOpen (p q : F) (i j : Fin 4) :
    IsOpen (normalizationRealBlowupTransitionDomain p q i j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hOpen := (normalizationRealCylinderTransitionDomain_isOpen p q).preimage
    (realNormalBlowupAmbientPoint_contDiff i).continuous
  have hDer := normalizationRealBlowupDividedNormal_contDiffAt p q i w hw.1
  have hCont : ContinuousAt (fun z : B =>
      realNormalBlowupDividedNormal (normalizationRealCylinderTransition p q) i z j) w :=
    (continuous_apply j).continuousAt.comp hDer.continuousAt
  exact Filter.inter_mem (hOpen.mem_nhds hw.1)
    (hCont.eventually (isOpen_ne.eventually_mem hw.2))

/-- The local transition is smooth on its entire open ordinary domain.
The formula gives an extension across the exceptional projective divisor. -/
theorem normalizationRealBlowupTransition_contDiffOn (p q : F) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (realNormalBlowupTransition (normalizationRealCylinderTransition p q) i j)
      (normalizationRealBlowupTransitionDomain p q i j) := by
  intro w hw
  let G := normalizationRealCylinderTransition p q
  by_cases hr : w.1 = 0
  · have hW : w = (0, w.2.1, w.2.2) := Prod.ext hr rfl
    have hAmbient : (w.2.1, (0 : V)) ∈ normalizationRealCylinderTransitionDomain p q := by
      have h := hw.1
      simpa [realNormalBlowupAmbientPoint, hr] using h
    have hG : ∀ᶠ v in 𝓝 ((w.2.1, 0) : U × V), ContDiffAt ℝ ∞ G v :=
      ((normalizationRealCylinderTransitionDomain_isOpen p q).eventually_mem hAmbient).mono
        (fun v hv => normalizationRealCylinderTransition_contDiffAt p q v hv)
    have hx := (normalizationRealCylinderTransition_zero_mem_iff p q w.2.1).mp hAmbient
    have hZero : ∀ᶠ x in 𝓝 w.2.1, (G (x, 0)).2 = 0 := by
      filter_upwards [((normalizationRealReflectionChart p).fixedChart.symm.trans
        (normalizationRealReflectionChart q).fixedChart).open_source.eventually_mem hx] with x hx'
      exact congrArg Prod.snd (normalizationRealCylinderTransition_zero p q x hx')
    have hj : realNormalBlowupDividedNormal G i (0, w.2.1, w.2.2) j ≠ 0 :=
      hW ▸ hw.2
    have h := realNormalBlowupTransition_contDiffAt_zero G i j w.2.1 w.2.2 hG hZero hj
    exact (hW.symm ▸ h).contDiffWithinAt
  · exact (realNormalBlowupTransition_contDiffAt_nonzero G i j w hr
      (normalizationRealCylinderTransition_contDiffAt p q _ hw.1) hw.2).contDiffWithinAt

/-- At zero radius the divided coordinate coincides with the
homogeneous transition of the actual projective normal bundle. -/
theorem normalizationRealBlowupDividedNormal_zero (p q : F) (i : Fin 4) (x z : U)
    (hx : x ∈ ((normalizationRealReflectionChart p).fixedChart.symm.trans
      (normalizationRealReflectionChart q).fixedChart).source) :
    realNormalBlowupDividedNormal (normalizationRealCylinderTransition p q) i (0, x, z) =
      normalizationRealNormalLinearTransition p q ((normalizationRealReflectionChart p).fixedChart.symm x)
        (realProjectiveThreeLift i z) := by
  have hG := (normalizationRealCylinderTransition_contDiffAt p q (x, 0)
    ((normalizationRealCylinderTransition_zero_mem_iff p q x).mpr hx)).differentiableAt (by simp)
  rw [realNormalBlowupDividedNormal_zero _ i x z hG,
    normalizationRealCylinderTransition_normalDerivative p q x hx]

theorem normalizationRealBlowupTransition_zero (p q : F) (i j : Fin 4) (x z : U)
    (hx : x ∈ ((normalizationRealReflectionChart p).fixedChart.symm.trans
      (normalizationRealReflectionChart q).fixedChart).source) :
    realNormalBlowupTransition (normalizationRealCylinderTransition p q) i j (0, x, z) =
      (0, (normalizationRealReflectionChart q).fixedChart ((normalizationRealReflectionChart p).fixedChart.symm x),
        realProjectiveThreeActionCoordinates i j (normalizationRealNormalLinearTransition p q
          ((normalizationRealReflectionChart p).fixedChart.symm x)) z) := by
  unfold realNormalBlowupTransition
  rw [normalizationRealBlowupDividedNormal_zero p q i x z hx]
  have hAt : realNormalBlowupAmbientPoint i (0, x, z) = (x, 0) := by
    simp [realNormalBlowupAmbientPoint]
  rw [hAt, normalizationRealCylinderTransition_zero p q x hx]
  simp only [zero_mul]
  rfl

end

end Uniruledness.AbelianCover
