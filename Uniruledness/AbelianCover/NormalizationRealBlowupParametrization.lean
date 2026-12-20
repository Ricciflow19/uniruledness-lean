import Uniruledness.AbelianCover.NormalizationComplexCylinderReflectionChart

/-!
# The actual point set and local parametrizations of the real blow-up
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev X := NormalizationComplexCylinder
private abbrev Q := NormalizationComplexCylinderOrbit
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev B := ℝ × (U × U)
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev Z := normalizationRealNormalProjectiveCore

local instance realBlowupFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩

/-- The resolution replaces every fixed orbit by its corresponding
fiber of the actual real projective normal bundle. -/
abbrev NormalizationRealCylinderBlowup :=
  ↥normalizationComplexCylinderFreeOrbit ⊕ NormalizationRealNormalProjectiveBundle

/-- Blow-down, equal to the original orbit on the free part and to
the real fixed base point on the projective exceptional part. -/
def normalizationRealBlowupDown : NormalizationRealCylinderBlowup → Q :=
  Sum.elim Subtype.val (fun w => normalizationRealCylinderFixedOrbit w.proj)

/-- The half-space of admissible local blow-up coordinates. -/
def normalizationRealBlowupParamDomain (p : F) (i : Fin 4) : Set B :=
  {w | 0 ≤ w.1 ∧ realNormalBlowupAmbientPoint i w ∈ (normalizationComplexCylinderReflectionChart p).target}

/-- The cylinder representative obtained from admissible local
coordinates, before passage to the sign orbit. -/
def normalizationRealBlowupRepresentative (p : F) (i : Fin 4) (w : B) : X :=
  (normalizationComplexCylinderReflectionChart p).symm (realNormalBlowupAmbientPoint i w)

theorem normalizationRealBlowupRepresentative_chart (p : F) (i : Fin 4) (w : B)
    (hw : w ∈ normalizationRealBlowupParamDomain p i) :
    normalizationComplexCylinderReflectionChart p (normalizationRealBlowupRepresentative p i w) =
      realNormalBlowupAmbientPoint i w :=
  (normalizationComplexCylinderReflectionChart p).right_inv hw.2

theorem normalizationRealBlowupRepresentative_mem_source (p : F) (i : Fin 4) (w : B)
    (hw : w ∈ normalizationRealBlowupParamDomain p i) :
    normalizationRealBlowupRepresentative p i w ∈ (normalizationComplexCylinderReflectionChart p).source :=
  (normalizationComplexCylinderReflectionChart p).map_target hw.2

theorem normalizationRealBlowupRepresentative_fixed_iff (p : F) (i : Fin 4) (w : B)
    (hw : w ∈ normalizationRealBlowupParamDomain p i) :
    normalizationComplexCylinderReflection (normalizationRealBlowupRepresentative p i w) =
      normalizationRealBlowupRepresentative p i w ↔ w.1 = 0 := by
  rw [normalizationComplexCylinderReflectionChart_fixed_iff p _ (normalizationRealBlowupRepresentative_mem_source p i w hw),
    normalizationRealBlowupRepresentative_chart p i w hw]
  change w.1 • realProjectiveThreeLift i w.2.2 = 0 ↔ _
  exact smul_eq_zero.trans (or_iff_left (realProjectiveThreeLift_ne_zero i w.2.2))

/-- The real fixed chart is defined at the base coordinate of any
admissible point of radius zero. -/
theorem normalizationRealBlowup_zero_fixedChart_target (p : F) (i : Fin 4) (w : B)
    (hw : w ∈ normalizationRealBlowupParamDomain p i) (hr : w.1 = 0) :
    w.2.1 ∈ (normalizationRealReflectionChart p).fixedChart.target := by
  have h := ((normalizationComplexCylinderReflectionChart_target p _).mp hw.2).1
  have hAt : realNormalBlowupAmbientPoint i w = (w.2.1, 0) := by simp [realNormalBlowupAmbientPoint, hr]
  rw [hAt] at h
  change (w.2.1, (0 : U)) ∈ (normalizationRealReflectionChart p).ambientChart.target
  simpa [normalizationRealCylinderAmbient] using h

/-- The exceptional point with the prescribed fixed point and
normalized homogeneous direction in the local projective bundle. -/
def normalizationRealBlowupExceptional (p : F) (i : Fin 4) (w : B) : N :=
  (Z.localTriv p).toOpenPartialHomeomorph.symm
    ((normalizationRealReflectionChart p).fixedChart.symm w.2.1, (realProjectiveThreeChart i).symm w.2.2)

theorem normalizationRealBlowupExceptional_trivialization (p : F) (i : Fin 4) (w : B)
    (hw : w ∈ normalizationRealBlowupParamDomain p i) (hr : w.1 = 0) :
    Z.localTriv p (normalizationRealBlowupExceptional p i w) =
      ((normalizationRealReflectionChart p).fixedChart.symm w.2.1, (realProjectiveThreeChart i).symm w.2.2) := by
  let C := (normalizationRealReflectionChart p).fixedChart
  have hBase := C.map_target (normalizationRealBlowup_zero_fixedChart_target p i w hw hr)
  exact (Z.localTriv p).toOpenPartialHomeomorph.right_inv ⟨hBase, mem_univ _⟩

theorem normalizationRealBlowupExceptional_proj (p : F) (i : Fin 4) (w : B)
    (hw : w ∈ normalizationRealBlowupParamDomain p i) (hr : w.1 = 0) :
    (normalizationRealBlowupExceptional p i w).proj = (normalizationRealReflectionChart p).fixedChart.symm w.2.1 := by
  let C := (normalizationRealReflectionChart p).fixedChart
  have hBase := C.map_target (normalizationRealBlowup_zero_fixedChart_target p i w hw hr)
  let e := (Z.localTriv p).toOpenPartialHomeomorph
  have hSrc : normalizationRealBlowupExceptional p i w ∈ e.source :=
    e.map_target ⟨hBase, mem_univ _⟩
  have h := congrArg Prod.fst (normalizationRealBlowupExceptional_trivialization p i w hw hr)
  exact ((Z.localTriv p).proj_toFun _ hSrc).symm.trans h

/-- Local charts are parametrized both at positive radius and at the
exceptional radius zero. -/
def normalizationRealBlowupParam (p : F) (i : Fin 4) (w : normalizationRealBlowupParamDomain p i) :
    NormalizationRealCylinderBlowup := by
  classical
  exact if hr : w.val.1 = 0 then Sum.inr (normalizationRealBlowupExceptional p i w.val)
    else Sum.inl ⟨normalizationComplexCylinderOrbitProjection (normalizationRealBlowupRepresentative p i w.val),
      (normalizationComplexCylinderOrbitProjection_mem_free_iff _).mpr
        (fun h => hr ((normalizationRealBlowupRepresentative_fixed_iff p i w.val w.property).mp h))⟩

theorem normalizationRealBlowupParam_zero (p : F) (i : Fin 4) (w : normalizationRealBlowupParamDomain p i)
    (hr : w.val.1 = 0) :
    normalizationRealBlowupParam p i w = Sum.inr (normalizationRealBlowupExceptional p i w.val) := by
  simp only [normalizationRealBlowupParam, dite_eq_left hr]

theorem normalizationRealBlowupParam_nonzero (p : F) (i : Fin 4) (w : normalizationRealBlowupParamDomain p i)
    (hr : w.val.1 ≠ 0) :
    ∃ y : ↥normalizationComplexCylinderFreeOrbit,
      normalizationRealBlowupParam p i w = Sum.inl y ∧
        y.val = normalizationComplexCylinderOrbitProjection (normalizationRealBlowupRepresentative p i w.val) := by
  unfold normalizationRealBlowupParam
  simp only [dite_eq_right hr]
  exact ⟨_, rfl, rfl⟩

theorem normalizationRealBlowupRepresentative_zero (p : F) (i : Fin 4) (w : B)
    (hw : w ∈ normalizationRealBlowupParamDomain p i) (hr : w.1 = 0) :
    normalizationRealBlowupRepresentative p i w =
      normalizationRealCylinderFixedInclusion ((normalizationRealReflectionChart p).fixedChart.symm w.2.1) := by
  have h := normalizationComplexCylinderReflectionChart_symm_apply p _ hw.2
  have hAt : realNormalBlowupAmbientPoint i w = (w.2.1, 0) := by simp [realNormalBlowupAmbientPoint, hr]
  rw [hAt] at h
  unfold normalizationRealBlowupRepresentative
  rw [hAt]
  apply Prod.ext
  · have hA : normalizationRealCylinderAmbient (w.2.1, (0 : V)) = (w.2.1, 0) := by simp [normalizationRealCylinderAmbient]
    rw [hA] at h
    exact h.1.trans ((normalizationRealReflectionChart p).fixedChart_symm_coe w.2.1
      (normalizationRealBlowup_zero_fixedChart_target p i w hw hr)).symm
  · apply Subtype.ext
    change ((normalizationComplexCylinderReflectionChart p).symm (w.2.1, 0)).2.val = 0
    rw [h.2]
    simp [normalizationRealCylinderTime]

/-- In every blow-up chart the blow-down map is the ordinary
continuous cylinder representative followed by orbit projection,
even at zero radius. -/
theorem normalizationRealBlowupDown_param (p : F) (i : Fin 4) (w : normalizationRealBlowupParamDomain p i) :
    normalizationRealBlowupDown (normalizationRealBlowupParam p i w) =
      normalizationComplexCylinderOrbitProjection (normalizationRealBlowupRepresentative p i w.val) := by
  by_cases hr : w.val.1 = 0
  · rw [normalizationRealBlowupParam_zero p i w hr]
    change normalizationRealCylinderFixedOrbit (normalizationRealBlowupExceptional p i w.val).proj = _
    rw [normalizationRealBlowupExceptional_proj p i w.val w.property hr,
      normalizationRealBlowupRepresentative_zero p i w.val w.property hr]
    rfl
  · obtain ⟨y, hy, hVal⟩ := normalizationRealBlowupParam_nonzero p i w hr
    rw [hy]
    exact hVal

private theorem lift_injective (i : Fin 4) : Injective (realProjectiveThreeLift i) := by
  intro a b h
  rw [← realProjectivePivotSplit_lift i a, ← realProjectivePivotSplit_lift i b] at h
  exact congrArg Prod.snd ((realProjectivePivotSplit i).injective h)

set_option maxHeartbeats 14000000 in
/-- Each of the actual blow-up coordinate parametrizations is injective.
At positive radius equality of sign orbits cannot reverse the
positive normalized pivot. At radius zero the local projective
trivialization is injective. -/
theorem normalizationRealBlowupParam_injective (p : F) (i : Fin 4) :
    Injective (normalizationRealBlowupParam p i) := by
  intro a b h
  by_cases ha : a.val.1 = 0
  · by_cases hb : b.val.1 = 0
    · rw [normalizationRealBlowupParam_zero p i a ha, normalizationRealBlowupParam_zero p i b hb] at h
      have he := congrArg (Z.localTriv p) (Sum.inr.inj h)
      rw [normalizationRealBlowupExceptional_trivialization p i a.val a.property ha,
        normalizationRealBlowupExceptional_trivialization p i b.val b.property hb] at he
      have hBase := ((normalizationRealReflectionChart p).fixedChart.symm.injOn
        (normalizationRealBlowup_zero_fixedChart_target p i a.val a.property ha)
        (normalizationRealBlowup_zero_fixedChart_target p i b.val b.property hb) (congrArg Prod.fst he))
      have hFiber := (realProjectiveThreeChart i).symm.injOn
        (show a.val.2.2 ∈ (realProjectiveThreeChart i).target from by simp)
        (show b.val.2.2 ∈ (realProjectiveThreeChart i).target from by simp)
        (congrArg Prod.snd he)
      exact Subtype.ext (Prod.ext (ha.trans hb.symm) (Prod.ext hBase hFiber))
    · obtain ⟨y, hy, _⟩ := normalizationRealBlowupParam_nonzero p i b hb
      rw [normalizationRealBlowupParam_zero p i a ha, hy] at h
      contradiction
  · by_cases hb : b.val.1 = 0
    · obtain ⟨y, hy, _⟩ := normalizationRealBlowupParam_nonzero p i a ha
      rw [hy, normalizationRealBlowupParam_zero p i b hb] at h
      contradiction
    · obtain ⟨y, hy, hY⟩ := normalizationRealBlowupParam_nonzero p i a ha
      obtain ⟨z, hz, hZ⟩ := normalizationRealBlowupParam_nonzero p i b hb
      rw [hy, hz] at h
      have hOrbit : normalizationComplexCylinderOrbitProjection (normalizationRealBlowupRepresentative p i a.val) =
          normalizationComplexCylinderOrbitProjection (normalizationRealBlowupRepresentative p i b.val) :=
        hY.symm.trans ((congrArg Subtype.val (Sum.inl.inj h)).trans hZ)
      have hRep := (involutionOrbitMap_eq_iff normalizationComplexCylinderReflection
        normalizationComplexCylinderReflection_involutive (normalizationRealBlowupRepresentative p i a.val)
        (normalizationRealBlowupRepresentative p i b.val)).mp hOrbit
      let e := normalizationComplexCylinderReflectionChart p
      have hA := normalizationRealBlowupRepresentative_chart p i a.val a.property
      have hB := normalizationRealBlowupRepresentative_chart p i b.val b.property
      have hPosA : 0 < a.val.1 := lt_of_le_of_ne a.property.1 (Ne.symm ha)
      have hPosB : 0 < b.val.1 := lt_of_le_of_ne b.property.1 (Ne.symm hb)
      rcases hRep with hRep | hRep
      · have hRaw := congrArg e hRep
        rw [hB, hA] at hRaw
        have hBase := congrArg (Prod.fst : U × V → U) hRaw
        change b.val.2.1 = a.val.2.1 at hBase
        have hNormal : b.val.1 • realProjectiveThreeLift i b.val.2.2 =
            a.val.1 • realProjectiveThreeLift i a.val.2.2 := congrArg Prod.snd hRaw
        have hR := congrFun hNormal i
        simp only [Pi.smul_apply, realProjectiveThreeLift_pivot, smul_eq_mul, mul_one] at hR
        have hLift := smul_right_injective V (ne_of_gt hPosA)
          (show a.val.1 • realProjectiveThreeLift i b.val.2.2 = a.val.1 • realProjectiveThreeLift i a.val.2.2 by simpa only [← hR] using hNormal)
        exact Subtype.ext (Prod.ext hR.symm (Prod.ext hBase.symm (lift_injective i hLift).symm))
      · have hRef := normalizationComplexCylinderReflectionChart_reflection p _
          (normalizationRealBlowupRepresentative_mem_source p i a.val a.property)
        have hRaw := congrArg e hRep
        rw [hB, hRef.2, hA] at hRaw
        have hNormal : b.val.1 • realProjectiveThreeLift i b.val.2.2 =
            -(a.val.1 • realProjectiveThreeLift i a.val.2.2) := congrArg Prod.snd hRaw
        have hR := congrFun hNormal i
        simp only [Pi.smul_apply, Pi.neg_apply, realProjectiveThreeLift_pivot, smul_eq_mul, mul_one] at hR
        linarith

end

end Uniruledness.AbelianCover
