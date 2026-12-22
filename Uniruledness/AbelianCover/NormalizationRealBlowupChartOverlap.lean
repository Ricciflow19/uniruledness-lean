import Uniruledness.AbelianCover.NormalizationRealBlowupLocalCharts

/-!
# Overlap domains for the actual normalization cylinder blow-up atlas
-/

namespace Uniruledness.AbelianCover

open Bundle Function Filter Set Topology
open scoped ContDiff Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev B := ℝ × (U × U)
private abbrev H := RealNormalBlowupHalfSpace
private abbrev X := NormalizationRealCylinderBlowup
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev Z := normalizationRealNormalProjectiveCore

local instance realBlowupOverlapFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩

set_option maxHeartbeats 16000000 in
/-- The actual chart intersection in parametrized coordinates is
precisely the smooth divided-normal overlap domain. -/
theorem normalizationRealBlowupParam_mem_overlap_iff (p q : F) (i j : Fin 4)
    (w : normalizationRealBlowupParamDomain p i) :
    normalizationRealBlowupParam p i w ∈ normalizationRealBlowupChartSource q j ↔
      w.val ∈ normalizationRealBlowupTransitionDomain p q i j := by
  let C := (normalizationRealReflectionChart p).fixedChart
  let D := (normalizationRealReflectionChart q).fixedChart
  let G := normalizationRealCylinderTransition p q
  by_cases hr : w.val.1 = 0
  · let z := normalizationRealBlowupExceptional p i w.val
    have hx := normalizationRealBlowup_zero_fixedChart_target p i w.val w.property hr
    have hProj : z.proj = C.symm w.val.2.1 :=
      normalizationRealBlowupExceptional_proj p i w.val w.property hr
    have hTriv := normalizationRealBlowupExceptional_trivialization p i w.val w.property hr
    have hAt : realNormalBlowupAmbientPoint i w.val = (w.val.2.1, 0) := by
      simp [realNormalBlowupAmbientPoint, hr]
    have hBase (hQ : z.proj ∈ D.source) :
        w.val.2.1 ∈ (C.symm.trans D).source := by
      refine ⟨hx, ?_⟩
      change C.symm w.val.2.1 ∈ D.source
      rw [← hProj]
      exact hQ
    have hFiber (hQ : z.proj ∈ D.source) :
        (((Z.localTriv q) z).2 ∈ (realProjectiveThreeChart j).source) ↔
          realNormalBlowupDividedNormal G i w.val j ≠ 0 := by
      have hSrc : z.proj ∈ C.source ∩ D.source :=
        ⟨hProj.symm ▸ C.map_target hx, hQ⟩
      have hChange := normalizationRealNormalProjective_trivialization_change p q z hSrc
      rw [hChange, hTriv]
      let A := normalizationRealNormalLinearTransition p q z.proj
      have hInj := normalizationRealNormalLinearTransition_injective p q z.proj hSrc
      rw [realProjectiveThreeAction_mem_chart_iff i j A hInj]
      have hw : w.val = (0, w.val.2.1, w.val.2.2) := Prod.ext hr rfl
      have he := normalizationRealBlowupDividedNormal_zero p q i w.val.2.1 w.val.2.2 (hBase hQ)
      change A (realProjectiveThreeLift i w.val.2.2) j ≠ 0 ↔ realNormalBlowupDividedNormal G i w.val j ≠ 0
      rw [hw, he]
      change normalizationRealNormalLinearTransition p q z.proj (realProjectiveThreeLift i w.val.2.2) j ≠ 0 ↔ _
      rw [hProj]
    rw [normalizationRealBlowupParam_zero p i w hr, normalizationRealBlowupExceptional_mem_chart_iff q j z]
    change (z.proj ∈ D.source ∧ ((Z.localTriv q) z).2 ∈ (realProjectiveThreeChart j).source) ↔
      (realNormalBlowupAmbientPoint i w.val ∈ normalizationRealCylinderTransitionDomain p q ∧
        realNormalBlowupDividedNormal G i w.val j ≠ 0)
    constructor
    · intro h
      exact ⟨hAt.symm ▸ (normalizationRealCylinderTransition_zero_mem_iff p q w.val.2.1).mpr (hBase h.1),
        (hFiber h.1).mp h.2⟩
    · intro h
      have hDomain : (w.val.2.1, (0 : V)) ∈ normalizationRealCylinderTransitionDomain p q := hAt ▸ h.1
      have hFixed := (normalizationRealCylinderTransition_zero_mem_iff p q w.val.2.1).mp hDomain
      have hQ : z.proj ∈ D.source := hProj.symm ▸ hFixed.2
      exact ⟨hQ, (hFiber hQ).mpr h.2⟩
  · obtain ⟨y, hy, hY⟩ := normalizationRealBlowupParam_nonzero p i w hr
    let x := normalizationRealBlowupRepresentative p i w.val
    let ep := normalizationComplexCylinderReflectionChart p
    let eq := normalizationComplexCylinderReflectionChart q
    have hEq : x ∈ eq.source ↔ realNormalBlowupAmbientPoint i w.val ∈ normalizationRealCylinderTransitionDomain p q :=
      normalizationComplexCylinderReflectionChart_overlap_iff p q _ w.property.2
    have hPivot (hq : x ∈ eq.source) : (eq x).2 j ≠ 0 ↔
        realNormalBlowupDividedNormal G i w.val j ≠ 0 := by
      have hTrans := normalizationComplexCylinderReflectionChart_transition p q _ ⟨w.property.2, hq⟩
      change eq x = G (realNormalBlowupAmbientPoint i w.val) at hTrans
      rw [hTrans]
      have hNorm := congrFun (realNormalBlowupDividedNormal_nonzero_radius G i w.val hr) j
      change w.val.1 * realNormalBlowupDividedNormal G i w.val j =
        (G (realNormalBlowupAmbientPoint i w.val)).2 j at hNorm
      rw [← hNorm, mul_ne_zero_iff]
      simp [hr]
    rw [hy, normalizationRealBlowupFree_mem_chart_iff q j x y hY]
    exact ⟨fun h => ⟨hEq.mp h.1, (hPivot h.1).mp h.2⟩,
      fun h => ⟨hEq.mpr h.1, (hPivot (hEq.mpr h.1)).mpr h.2⟩⟩

/-- Consequently the overlap source of the actual half-space charts
is open, even at the exceptional divisor. -/
theorem normalizationRealBlowupPartialChart_overlap_source (p q : F) (i j : Fin 4) :
    ((normalizationRealBlowupPartialChart p i).symm.trans
      (normalizationRealBlowupPartialChart q j)).source =
      (normalizationRealBlowupPartialChart p i).target ∩
        (Subtype.val : H → B) ⁻¹' normalizationRealBlowupTransitionDomain p q i j := by
  ext w
  constructor
  · intro h
    have hT : w ∈ (normalizationRealBlowupPartialChart p i).target := h.1
    refine ⟨hT, ?_⟩
    apply (normalizationRealBlowupParam_mem_overlap_iff p q i j ⟨w.val, hT⟩).mp
    rw [← normalizationRealBlowupPartialChart_symm p i w hT]
    exact h.2
  · rintro ⟨hT, hD⟩
    refine ⟨hT, ?_⟩
    change (normalizationRealBlowupPartialChart p i).symm w ∈ normalizationRealBlowupChartSource q j
    rw [normalizationRealBlowupPartialChart_symm p i w hT]
    exact (normalizationRealBlowupParam_mem_overlap_iff p q i j ⟨w.val, hT⟩).mpr hD

theorem normalizationRealBlowupPartialChart_overlap_isOpen (p q : F) (i j : Fin 4) :
    IsOpen (((normalizationRealBlowupPartialChart p i).symm.trans
      (normalizationRealBlowupPartialChart q j)).source) := by
  rw [normalizationRealBlowupPartialChart_overlap_source]
  exact (normalizationRealBlowupChartTarget_isOpen p i).inter
    ((normalizationRealBlowupTransitionDomain_isOpen p q i j).preimage continuous_subtype_val)

end

end Uniruledness.AbelianCover
