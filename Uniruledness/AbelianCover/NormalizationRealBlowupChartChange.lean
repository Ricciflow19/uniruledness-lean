import Uniruledness.AbelianCover.NormalizationRealBlowupChartOverlap

/-!
# The actual blow-up chart changes, extended smoothly through radius zero
-/

namespace Uniruledness.AbelianCover

open Bundle Function Filter Set Topology
open scoped ContDiff Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev A := U × V
private abbrev B := ℝ × (U × U)
private abbrev H := RealNormalBlowupHalfSpace
private abbrev X := NormalizationRealCylinderBlowup
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev Z := normalizationRealNormalProjectiveCore

local instance realBlowupChartChangeFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩

set_option maxHeartbeats 16000000 in
/-- On the actual overlap the radial and projective transition
is precisely the smooth divided-normal formula. -/
theorem normalizationRealBlowupParam_chartChange (p q : F) (i j : Fin 4)
    (w : normalizationRealBlowupParamDomain p i)
    (hw : w.val ∈ normalizationRealBlowupTransitionDomain p q i j) :
    (normalizationRealBlowupPartialChart q j (normalizationRealBlowupParam p i w)).val =
      realNormalBlowupTransition (normalizationRealCylinderTransition p q) i j w.val := by
  let C := (normalizationRealReflectionChart p).fixedChart
  let D := (normalizationRealReflectionChart q).fixedChart
  let G := normalizationRealCylinderTransition p q
  let T := realNormalBlowupTransition G i j w.val
  by_cases hr : w.val.1 = 0
  · let z := normalizationRealBlowupExceptional p i w.val
    have hZ : (Sum.inr z : X) ∈ normalizationRealBlowupChartSource q j := by
      rw [← normalizationRealBlowupParam_zero p i w hr]
      exact (normalizationRealBlowupParam_mem_overlap_iff p q i j w).mpr hw
    have hProj : z.proj = C.symm w.val.2.1 :=
      normalizationRealBlowupExceptional_proj p i w.val w.property hr
    have hTriv := normalizationRealBlowupExceptional_trivialization p i w.val w.property hr
    have hFixed := (normalizationRealBlowupExceptional_mem_chart_iff q j z).mp hZ
    have hSrc : z.proj ∈ C.source ∩ D.source := by
      refine ⟨?_, hFixed.1⟩
      rw [hProj]
      exact C.map_target (normalizationRealBlowup_zero_fixedChart_target p i w.val w.property hr)
    have hx : w.val.2.1 ∈ (C.symm.trans D).source := by
      refine ⟨normalizationRealBlowup_zero_fixedChart_target p i w.val w.property hr, ?_⟩
      change C.symm w.val.2.1 ∈ D.source
      rw [← hProj]
      exact hSrc.2
    let L := normalizationRealNormalLinearTransition p q z.proj
    have hInj := normalizationRealNormalLinearTransition_injective p q z.proj hSrc
    have hChange := normalizationRealNormalProjective_trivialization_change p q z hSrc
    change ((Z.localTriv q) z).2 = realProjectiveLinearAction L hInj ((Z.localTriv p) z).2 at hChange
    rw [hTriv] at hChange
    have hPivot := (realProjectiveThreeAction_mem_chart_iff i j L hInj w.val.2.2).mp
      (hChange ▸ hFixed.2)
    have hAff := realProjectiveThreeAction_chart_apply i j L hInj w.val.2.2 hPivot
    rw [← hChange] at hAff
    rw [normalizationRealBlowupParam_zero p i w hr, normalizationRealBlowupPartialChart_exceptional_apply q j z hZ,
      hAff]
    change (0, D z.proj, realProjectiveThreeActionCoordinates i j L w.val.2.2) = T
    rw [show L = normalizationRealNormalLinearTransition p q (C.symm w.val.2.1) by
      change normalizationRealNormalLinearTransition p q z.proj = _
      rw [hProj], hProj]
    have hW : w.val = (0, w.val.2.1, w.val.2.2) := Prod.ext hr rfl
    change _ = realNormalBlowupTransition G i j w.val
    conv_rhs => rw [hW, normalizationRealBlowupTransition_zero p q i j w.val.2.1 w.val.2.2 hx]
  · obtain ⟨y, hy, hY⟩ := normalizationRealBlowupParam_nonzero p i w hr
    let x := normalizationRealBlowupRepresentative p i w.val
    let eq := normalizationComplexCylinderReflectionChart q
    have hFree : (Sum.inl y : X) ∈ normalizationRealBlowupChartSource q j := by
      rw [← hy]
      exact (normalizationRealBlowupParam_mem_overlap_iff p q i j w).mpr hw
    have hSrc := (normalizationRealBlowupFree_mem_chart_iff q j x y hY).mp hFree
    have hOrd := normalizationComplexCylinderReflectionChart_transition p q _ ⟨w.property.2, hSrc.1⟩
    change eq x = G (realNormalBlowupAmbientPoint i w.val) at hOrd
    let v := realNormalBlowupDividedNormal G i w.val
    have hv : v j ≠ 0 := hw.2
    have hp : 0 < w.val.1 := lt_of_le_of_ne w.property.1 (Ne.symm hr)
    have hRad : 0 < T.1 := realNormalBlowupTransition_radius_pos G i j w.val hp hv
    have hRe := realNormalBlowupTransition_reconstruct G i j w.val hp hv
    change realNormalBlowupAmbientPoint j T =
      ((G (realNormalBlowupAmbientPoint i w.val)).1, (|v j| / v j) •
        (G (realNormalBlowupAmbientPoint i w.val)).2) at hRe
    rw [← hOrd] at hRe
    have hRep : ∃ xx : NormalizationComplexCylinder, xx ∈ eq.source ∧
        realNormalBlowupAmbientPoint j T = eq xx ∧
        normalizationComplexCylinderOrbitProjection xx = normalizationComplexCylinderOrbitProjection x := by
      rcases lt_or_gt_of_ne hv with hNeg | hPos
      · let xx := normalizationComplexCylinderReflection x
        have hReflect := normalizationComplexCylinderReflectionChart_reflection q x hSrc.1
        refine ⟨xx, hReflect.1, ?_, involutionOrbitMap_involution _ _ _⟩
        have hFactor : |v j| / v j = -1 := by rw [abs_of_neg hNeg, neg_div, div_self hv]
        rw [hRe, hFactor, neg_one_smul, hReflect.2]
      · refine ⟨x, hSrc.1, ?_, rfl⟩
        have hFactor : |v j| / v j = 1 := by rw [abs_of_pos hPos, div_self hv]
        rw [hRe, hFactor, one_smul]
    obtain ⟨xx, hXX, hRe', hOrb⟩ := hRep
    have hT : T ∈ normalizationRealBlowupParamDomain q j :=
      ⟨hRad.le, hRe'.symm ▸ eq.map_source hXX⟩
    obtain ⟨y', hy', hY'⟩ := normalizationRealBlowupParam_nonzero q j ⟨T, hT⟩ hRad.ne'
    have hEq : y' = y := by
      apply Subtype.ext
      rw [hY', hY]
      change normalizationComplexCylinderOrbitProjection (eq.symm (realNormalBlowupAmbientPoint j T)) = _
      rw [hRe', eq.left_inv hXX, hOrb]
    have hParam : normalizationRealBlowupParam q j ⟨T, hT⟩ = normalizationRealBlowupParam p i w := by
      rw [hy', hEq, hy]
    rw [← hParam, normalizationRealBlowupPartialChart_apply_param]

/-- The actual partial chart transition, as a map into the ordinary
radial-product space, is the smooth formula on its full overlap. -/
theorem normalizationRealBlowupPartialChart_change (p q : F) (i j : Fin 4) (w : H)
    (hw : w ∈ ((normalizationRealBlowupPartialChart p i).symm.trans
      (normalizationRealBlowupPartialChart q j)).source) :
    (((normalizationRealBlowupPartialChart p i).symm.trans (normalizationRealBlowupPartialChart q j)) w).val =
      realNormalBlowupTransition (normalizationRealCylinderTransition p q) i j w.val := by
  have h := normalizationRealBlowupParam_chartChange p q i j ⟨w.val, hw.1⟩
    ((normalizationRealBlowupPartialChart_overlap_source p q i j ▸ hw).2)
  change (normalizationRealBlowupPartialChart q j ((normalizationRealBlowupPartialChart p i).symm w)).val = _
  rw [normalizationRealBlowupPartialChart_symm p i w hw.1]
  exact h

/-- Continuity on the entire actual half-space overlap, including
its exceptional boundary points. -/
theorem normalizationRealBlowupPartialChart_change_continuousOn (p q : F) (i j : Fin 4) :
    ContinuousOn ((normalizationRealBlowupPartialChart p i).symm.trans
      (normalizationRealBlowupPartialChart q j))
      ((normalizationRealBlowupPartialChart p i).symm.trans
        (normalizationRealBlowupPartialChart q j)).source := by
  let e := (normalizationRealBlowupPartialChart p i).symm.trans (normalizationRealBlowupPartialChart q j)
  have hCont := (normalizationRealBlowupTransition_contDiffOn p q i j).continuousOn.comp
    (continuous_subtype_val.continuousOn : ContinuousOn (Subtype.val : H → B) e.source)
    (fun w hw => (normalizationRealBlowupPartialChart_overlap_source p q i j ▸ hw).2)
  exact Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    (hCont.congr (fun w hw => normalizationRealBlowupPartialChart_change p q i j w hw))

end

end Uniruledness.AbelianCover
