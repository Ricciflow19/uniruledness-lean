import Uniruledness.AbelianCover.NormalizationRealBlowupParametrization

/-!
# Partial coordinate equivalences for the actual real blow-up
-/

namespace Uniruledness.AbelianCover

open Bundle Function Filter Set Topology
open scoped Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev B := ℝ × (U × U)
private abbrev X := NormalizationRealCylinderBlowup
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev Z := normalizationRealNormalProjectiveCore

local instance realBlowupLocalChartsFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩

/-- The ordinary seven-dimensional half-space of real blow-up coordinates. -/
abbrev RealNormalBlowupHalfSpace := {w : B // 0 ≤ w.1}

private abbrev H := RealNormalBlowupHalfSpace

instance realNormalBlowupHalfSpace_nonempty : Nonempty H := ⟨⟨0, le_rfl⟩⟩

def normalizationRealBlowupChartTarget (p : F) (i : Fin 4) : Set H :=
  Subtype.val ⁻¹' normalizationRealBlowupParamDomain p i

theorem normalizationRealBlowupChartTarget_isOpen (p : F) (i : Fin 4) :
    IsOpen (normalizationRealBlowupChartTarget p i) := by
  have he : normalizationRealBlowupChartTarget p i =
      (fun w : H => realNormalBlowupAmbientPoint i w.val) ⁻¹' (normalizationComplexCylinderReflectionChart p).target := by
    ext w
    exact ⟨fun h => h.2, fun h => ⟨w.property, h⟩⟩
  rw [he]
  exact (normalizationComplexCylinderReflectionChart p).open_target.preimage
    ((realNormalBlowupAmbientPoint_contDiff i).continuous.comp continuous_subtype_val)

/-- The image of a coordinate parametrization is the chart source. -/
def normalizationRealBlowupChartSource (p : F) (i : Fin 4) : Set X :=
  range (normalizationRealBlowupParam p i)

private def paramTotal (p : F) (i : Fin 4) (w : H) : X := by
  classical
  exact if hw : w ∈ normalizationRealBlowupChartTarget p i then normalizationRealBlowupParam p i ⟨w.val, hw⟩
  else Sum.inr (normalizationRealBlowupExceptional p i w.val)

private theorem paramTotal_bijective (p : F) (i : Fin 4) :
    BijOn (paramTotal p i) (normalizationRealBlowupChartTarget p i) (normalizationRealBlowupChartSource p i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    exact ⟨⟨w.val, hw⟩, by simp only [paramTotal, dite_eq_left hw]⟩
  · intro a ha b hb h
    simp only [paramTotal, dite_eq_left ha, dite_eq_left hb] at h
    exact Subtype.ext (congrArg (fun w : normalizationRealBlowupParamDomain p i => w.val) (normalizationRealBlowupParam_injective p i h))
  · rintro x ⟨w, rfl⟩
    exact ⟨⟨w.val, w.property.1⟩, w.property, by simp only [paramTotal, dite_eq_left (show
      (⟨w.val, w.property.1⟩ : H) ∈ normalizationRealBlowupChartTarget p i from w.property)]⟩

/-- A partial coordinate equivalence onto the actual open half-space
domain. Its topological properties will follow from the chart
transition formulas and the compatible-atlas topology. -/
def normalizationRealBlowupPartialChart (p : F) (i : Fin 4) : PartialEquiv X H :=
  ((paramTotal_bijective p i).toPartialEquiv (paramTotal p i)
    (normalizationRealBlowupChartTarget p i) (normalizationRealBlowupChartSource p i)).symm

theorem normalizationRealBlowupPartialChart_source (p : F) (i : Fin 4) :
    (normalizationRealBlowupPartialChart p i).source = normalizationRealBlowupChartSource p i := rfl

theorem normalizationRealBlowupPartialChart_target (p : F) (i : Fin 4) :
    (normalizationRealBlowupPartialChart p i).target = normalizationRealBlowupChartTarget p i := rfl

theorem normalizationRealBlowupPartialChart_symm (p : F) (i : Fin 4) (w : H)
    (hw : w ∈ (normalizationRealBlowupPartialChart p i).target) :
    (normalizationRealBlowupPartialChart p i).symm w =
      normalizationRealBlowupParam p i ⟨w.val, hw⟩ := by
  change w ∈ normalizationRealBlowupChartTarget p i at hw
  change paramTotal p i w = _
  simp only [paramTotal, dite_eq_left hw]

theorem normalizationRealBlowupPartialChart_apply_param (p : F) (i : Fin 4)
    (w : normalizationRealBlowupParamDomain p i) :
    normalizationRealBlowupPartialChart p i (normalizationRealBlowupParam p i w) =
      (⟨w.val, w.property.1⟩ : H) := by
  let e := normalizationRealBlowupPartialChart p i
  let w' : H := ⟨w.val, w.property.1⟩
  have hw : w' ∈ e.target := w.property
  have h := normalizationRealBlowupPartialChart_symm p i w' hw
  rw [← h]
  exact e.right_inv hw

/-- The chart image on the exceptional divisor is exactly the product
of its fixed-locus chart source with the projective pivot chart source. -/
theorem normalizationRealBlowupExceptional_mem_chart_iff (p : F) (i : Fin 4) (z : N) :
    (Sum.inr z : X) ∈ normalizationRealBlowupChartSource p i ↔
      z.proj ∈ (normalizationRealReflectionChart p).fixedChart.source ∧
        ((Z.localTriv p) z).2 ∈ (realProjectiveThreeChart i).source := by
  let C := (normalizationRealReflectionChart p).fixedChart
  let e := (Z.localTriv p).toOpenPartialHomeomorph
  constructor
  · rintro ⟨w, hw⟩
    by_cases hR : w.val.1 = 0
    · rw [normalizationRealBlowupParam_zero p i w hR] at hw
      have he := Sum.inr.inj hw
      rw [← he, normalizationRealBlowupExceptional_proj p i w.val w.property hR,
        normalizationRealBlowupExceptional_trivialization p i w.val w.property hR]
      exact ⟨C.map_target (normalizationRealBlowup_zero_fixedChart_target p i w.val w.property hR),
        (realProjectiveThreeChart i).map_target (by simp)⟩
    · obtain ⟨y, hy, _⟩ := normalizationRealBlowupParam_nonzero p i w hR
      rw [hy] at hw
      contradiction
  · rintro ⟨hz, hPivot⟩
    let w : B := (0, C z.proj, realProjectiveThreeChart i ((Z.localTriv p) z).2)
    have hw : w ∈ normalizationRealBlowupParamDomain p i := by
      refine ⟨le_rfl, ?_⟩
      apply (normalizationComplexCylinderReflectionChart_target p _).mpr
      have hAt : realNormalBlowupAmbientPoint i w = (C z.proj, 0) := by simp [w, realNormalBlowupAmbientPoint]
      rw [hAt]
      constructor
      · have h := C.map_source hz
        change (C z.proj, (0 : U)) ∈ (normalizationRealReflectionChart p).ambientChart.target at h
        simpa [normalizationRealCylinderAmbient] using h
      · simp [normalizationRealCylinderTime]
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [normalizationRealBlowupParam_zero p i _ rfl]
    congr 1
    change e.symm (C.symm (C z.proj), (realProjectiveThreeChart i).symm
      (realProjectiveThreeChart i ((Z.localTriv p) z).2)) = z
    rw [C.left_inv hz, (realProjectiveThreeChart i).left_inv hPivot]
    have hEq : e z = (z.proj, ((Z.localTriv p) z).2) :=
      Prod.ext ((Z.localTriv p).proj_toFun z hz) rfl
    rw [← hEq, e.left_inv hz]

/-- The actual chart coordinate of an exceptional point consists of
radius zero and its fixed and projective chart coordinates. -/
theorem normalizationRealBlowupPartialChart_exceptional_apply (p : F) (i : Fin 4) (z : N)
    (hz : (Sum.inr z : X) ∈ normalizationRealBlowupChartSource p i) :
    (normalizationRealBlowupPartialChart p i (Sum.inr z)).val =
      (0, (normalizationRealReflectionChart p).fixedChart z.proj,
        realProjectiveThreeChart i ((Z.localTriv p) z).2) := by
  let e := normalizationRealBlowupPartialChart p i
  let w := e (Sum.inr z)
  have hw : w ∈ e.target := e.map_source hz
  have hParam := (normalizationRealBlowupPartialChart_symm p i w hw).symm.trans (e.left_inv hz)
  have hr : w.val.1 = 0 := by
    by_contra h
    obtain ⟨y, hy, _⟩ := normalizationRealBlowupParam_nonzero p i ⟨w.val, hw⟩ h
    rw [hy] at hParam
    contradiction
  rw [normalizationRealBlowupParam_zero p i _ hr] at hParam
  have hExc := Sum.inr.inj hParam
  have hProj := normalizationRealBlowupExceptional_proj p i w.val hw hr
  have hTriv := normalizationRealBlowupExceptional_trivialization p i w.val hw hr
  rw [hExc] at hProj hTriv
  have hBase : (normalizationRealReflectionChart p).fixedChart z.proj = w.val.2.1 := by
    rw [hProj, (normalizationRealReflectionChart p).fixedChart.right_inv
      (normalizationRealBlowup_zero_fixedChart_target p i w.val hw hr)]
  have hFiber := congrArg Prod.snd hTriv
  have hAff : realProjectiveThreeChart i ((Z.localTriv p) z).2 = w.val.2.2 := by
    rw [hFiber, (realProjectiveThreeChart i).right_inv (by simp)]
  exact Prod.ext hr (Prod.ext hBase.symm hAff.symm)

/-- Every exceptional point lies in an actual blow-up chart. -/
theorem normalizationRealBlowupExceptional_cover (z : N) :
    ∃ (p : F) (i : Fin 4), (Sum.inr z : X) ∈ normalizationRealBlowupChartSource p i := by
  let p := z.proj
  obtain ⟨i, hi⟩ := realProjectiveThreeChart_cover ((Z.localTriv p) z).2
  exact ⟨p, i, (normalizationRealBlowupExceptional_mem_chart_iff p i z).mpr
    ⟨(normalizationRealReflectionChart p).fixedChart_center_mem, hi⟩⟩

/-- A positive-pivot cylinder representative has explicit unique
blow-up coordinates in its chosen cylinder chart. -/
def normalizationRealBlowupPositiveCoordinates (i : Fin 4) (v : U × V) : B :=
  (v.2 i, v.1, realProjectivePivotCoordinates i (fun k => v.2 k.val / v.2 i))

theorem normalizationRealBlowupPositiveCoordinates_reconstruct (i : Fin 4) (v : U × V)
    (hi : v.2 i ≠ 0) :
    realNormalBlowupAmbientPoint i (normalizationRealBlowupPositiveCoordinates i v) = v := by
  change (v.1, v.2 i • realProjectiveThreeLift i
    (realProjectivePivotCoordinates i (fun k => v.2 k.val / v.2 i))) = _
  rw [realProjectiveThreeLift_normalize i v.2 hi, smul_smul, mul_inv_cancel₀ hi, one_smul]

theorem normalizationRealBlowupPositiveCoordinates_param (p : F) (i : Fin 4)
    (x : NormalizationComplexCylinder) (hx : x ∈ (normalizationComplexCylinderReflectionChart p).source)
    (hi : 0 < (normalizationComplexCylinderReflectionChart p x).2 i) :
    ∃ w : normalizationRealBlowupParamDomain p i,
      w.val = normalizationRealBlowupPositiveCoordinates i (normalizationComplexCylinderReflectionChart p x) ∧
      ∃ y : ↥normalizationComplexCylinderFreeOrbit,
        normalizationRealBlowupParam p i w = Sum.inl y ∧
          y.val = normalizationComplexCylinderOrbitProjection x := by
  let e := normalizationComplexCylinderReflectionChart p
  let w := normalizationRealBlowupPositiveCoordinates i (e x)
  have hRe := normalizationRealBlowupPositiveCoordinates_reconstruct i (e x) hi.ne'
  have hw : w ∈ normalizationRealBlowupParamDomain p i := ⟨hi.le, hRe.symm ▸ e.map_source hx⟩
  refine ⟨⟨w, hw⟩, rfl, ?_⟩
  obtain ⟨y, hy, hY⟩ := normalizationRealBlowupParam_nonzero p i ⟨w, hw⟩ hi.ne'
  refine ⟨y, hy, hY.trans ?_⟩
  change normalizationComplexCylinderOrbitProjection (e.symm (realNormalBlowupAmbientPoint i w)) = _
  rw [hRe, e.left_inv hx]

/-- The free-orbit chart image is characterized by the invariant
cylinder domain and a nonzero homogeneous pivot. -/
theorem normalizationRealBlowupFree_mem_chart_iff (p : F) (i : Fin 4)
    (x : NormalizationComplexCylinder) (y : ↥normalizationComplexCylinderFreeOrbit)
    (hy : y.val = normalizationComplexCylinderOrbitProjection x) :
    (Sum.inl y : X) ∈ normalizationRealBlowupChartSource p i ↔
      x ∈ (normalizationComplexCylinderReflectionChart p).source ∧
        (normalizationComplexCylinderReflectionChart p x).2 i ≠ 0 := by
  let e := normalizationComplexCylinderReflectionChart p
  constructor
  · rintro ⟨w, hw⟩
    by_cases hR : w.val.1 = 0
    · rw [normalizationRealBlowupParam_zero p i w hR] at hw
      contradiction
    · obtain ⟨z, hz, hZ⟩ := normalizationRealBlowupParam_nonzero p i w hR
      rw [hz] at hw
      have hEq := hZ.symm.trans ((congrArg Subtype.val (Sum.inl.inj hw)).trans hy)
      have hOrbit := (involutionOrbitMap_eq_iff normalizationComplexCylinderReflection
        normalizationComplexCylinderReflection_involutive (normalizationRealBlowupRepresentative p i w.val) x).mp hEq
      have hRep := normalizationRealBlowupRepresentative_mem_source p i w.val w.property
      have hC := normalizationRealBlowupRepresentative_chart p i w.val w.property
      rcases hOrbit with hOrbit | hOrbit
      · rw [hOrbit]
        refine ⟨hRep, ?_⟩
        change (e (normalizationRealBlowupRepresentative p i w.val)).2 i ≠ 0
        rw [hC]
        change (w.val.1 • realProjectiveThreeLift i w.val.2.2) i ≠ 0
        simpa using hR
      · rw [hOrbit]
        have hRef := normalizationComplexCylinderReflectionChart_reflection p _ hRep
        refine ⟨hRef.1, ?_⟩
        rw [hRef.2, hC]
        change (-(w.val.1 • realProjectiveThreeLift i w.val.2.2)) i ≠ 0
        simpa using hR
  · rintro ⟨hx, hi⟩
    rcases lt_or_gt_of_ne hi with hNeg | hPos
    · have hRef := normalizationComplexCylinderReflectionChart_reflection p x hx
      have hP : 0 < (e (normalizationComplexCylinderReflection x)).2 i := by
        change 0 < (normalizationComplexCylinderReflectionChart p (normalizationComplexCylinderReflection x)).2 i
        rw [hRef.2]
        change 0 < -((e x).2 i)
        exact neg_pos.mpr hNeg
      obtain ⟨w, _, z, hz, hZ⟩ := normalizationRealBlowupPositiveCoordinates_param p i
        (normalizationComplexCylinderReflection x) hRef.1 hP
      refine ⟨w, hz.trans (congrArg Sum.inl (Subtype.ext ?_))⟩
      rw [hZ, hy]
      exact involutionOrbitMap_involution _ _ _
    · obtain ⟨w, _, z, hz, hZ⟩ := normalizationRealBlowupPositiveCoordinates_param p i x hx hPos
      exact ⟨w, hz.trans (congrArg Sum.inl (Subtype.ext (hZ.trans hy.symm)))⟩

end

end Uniruledness.AbelianCover
