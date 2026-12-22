import Uniruledness.AbelianCover.NormalizationRealBlowupChartChange
import Uniruledness.AbelianCover.NormalizationComplexPathConnected
import Uniruledness.AbelianCover.InvolutionOrbitCoordinateChart

/-!
# Compatibility with the existing open free orbit space
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology TopologicalSpace
open scoped ContDiff Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev A := U × V
private abbrev B := ℝ × (U × U)
private abbrev H := RealNormalBlowupHalfSpace
private abbrev Y := NormalizationComplexCylinder
private abbrev Q := NormalizationComplexCylinderOrbit
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev X := NormalizationRealCylinderBlowup

/-- A positive-time point supplies a reference free orbit. -/
theorem normalizationComplexCylinderFreeOrbit_nonempty : Nonempty O := by
  letI := normalizationComplexPoints_pathConnected
  let z : normalizationComplexPoints := Classical.choice (inferInstance : Nonempty normalizationComplexPoints)
  let x : Y := (z, ⟨1, by norm_num⟩)
  refine ⟨⟨normalizationComplexCylinderOrbitProjection x, (normalizationComplexCylinderOrbitProjection_mem_free_iff x).mpr ?_⟩⟩
  intro h
  have hT := (normalizationComplexCylinderReflection_fixed_iff x).mp h
  norm_num [x] at hT

/-- The original free orbit space is an entire local model of the
blow-up topology. -/
def normalizationRealBlowupFreePartialChart : PartialEquiv X O where
  toFun := Sum.elim id (fun _ => Classical.choice normalizationComplexCylinderFreeOrbit_nonempty)
  invFun := Sum.inl
  source := range Sum.inl
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => mem_range_self y
  left_inv' := by
    rintro _ ⟨y, rfl⟩
    rfl
  right_inv' := fun _ _ => rfl

/-- The positive pivot sheet of the actual cylinder chart. The orbit
projection identifies it with the corresponding free chart overlap. -/
def normalizationRealBlowupPositiveSheet (p : F) (i : Fin 4) : Opens Y := by
  let e := normalizationComplexCylinderReflectionChart p
  let S : Set A := (fun v : A => v.2 i) ⁻¹' Ioi (0 : ℝ)
  have hS : IsOpen S := isOpen_Ioi.preimage ((continuous_apply i).comp continuous_snd)
  exact ⟨e.source ∩ e ⁻¹' S, e.continuousOn.isOpen_inter_preimage e.open_source hS⟩

theorem normalizationRealBlowupPositiveSheet_free (p : F) (i : Fin 4) (x : normalizationRealBlowupPositiveSheet p i) :
    normalizationComplexCylinderReflection x.val ≠ x.val := by
  intro h
  have hZero := (normalizationComplexCylinderReflectionChart_fixed_iff p x.val x.property.1).mp h
  have hPivot := congrFun hZero i
  change (normalizationComplexCylinderReflectionChart p x.val).2 i = 0 at hPivot
  exact (ne_of_gt x.property.2) hPivot

def normalizationRealBlowupPositiveSheetOrbit (p : F) (i : Fin 4) (x : normalizationRealBlowupPositiveSheet p i) : O :=
  ⟨normalizationComplexCylinderOrbitProjection x.val,
    (normalizationComplexCylinderOrbitProjection_mem_free_iff x.val).mpr
      (normalizationRealBlowupPositiveSheet_free p i x)⟩

theorem normalizationRealBlowupPositiveSheetOrbit_continuous (p : F) (i : Fin 4) :
    Continuous (normalizationRealBlowupPositiveSheetOrbit p i) :=
  (normalizationComplexCylinderOrbitProjection_continuous.comp continuous_subtype_val).subtype_mk _

theorem normalizationRealBlowupPositiveSheetOrbit_isOpenMap (p : F) (i : Fin 4) :
    IsOpenMap (normalizationRealBlowupPositiveSheetOrbit p i) := by
  intro S hS
  let T := normalizationRealBlowupPositiveSheet p i
  have hOpen : IsOpen ((fun x : T => normalizationComplexCylinderOrbitProjection x.val) '' S) :=
    (normalizationComplexCylinderOrbitProjection_isOpenMap.domRestrict T.isOpen) S hS
  have hEq : normalizationRealBlowupPositiveSheetOrbit p i '' S =
      Subtype.val ⁻¹' ((fun x : T => normalizationComplexCylinderOrbitProjection x.val) '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, Subtype.ext h⟩
  rw [hEq]
  exact hOpen.preimage continuous_subtype_val

/-- The positive-sheet orbit map parametrizes exactly the free chart
intersection, since any nonzero pivot has a unique positive sign. -/
theorem normalizationRealBlowupPositiveSheetOrbit_range (p : F) (i : Fin 4) :
    range (normalizationRealBlowupPositiveSheetOrbit p i) =
      Sum.inl ⁻¹' normalizationRealBlowupChartSource p i := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (normalizationRealBlowupFree_mem_chart_iff p i x.val _ rfl).mpr
      ⟨x.property.1, ne_of_gt x.property.2⟩
  · intro hy
    obtain ⟨x, hx⟩ := normalizationComplexCylinderOrbitProjection_surjective y.val
    have h := (normalizationRealBlowupFree_mem_chart_iff p i x y hx.symm).mp hy
    rcases lt_or_gt_of_ne h.2 with hNeg | hPos
    · have hRef := normalizationComplexCylinderReflectionChart_reflection p x h.1
      have hPivot : 0 < (normalizationComplexCylinderReflectionChart p (normalizationComplexCylinderReflection x)).2 i := by
        rw [hRef.2]
        exact neg_pos.mpr hNeg
      refine ⟨⟨normalizationComplexCylinderReflection x, hRef.1, hPivot⟩, Subtype.ext ?_⟩
      exact (involutionOrbitMap_involution _ _ x).trans hx
    · exact ⟨⟨x, h.1, hPos⟩, Subtype.ext hx⟩

/-- The formulas reconstructing positive-pivot coordinates are smooth
on the nonzero-pivot region. -/
theorem normalizationRealBlowupPositiveCoordinates_contDiffAt (i : Fin 4) (v : A)
    (hv : v.2 i ≠ 0) :
    ContDiffAt ℝ ∞ (normalizationRealBlowupPositiveCoordinates i) v := by
  have hCoord (j : Fin 4) : ContDiffAt ℝ ∞ (fun z : A => z.2 j) v :=
    ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).contDiff.contDiffAt).comp v contDiff_snd.contDiffAt
  have hRatio : ContDiffAt ℝ ∞ (fun z : A => (fun j : {j : Fin 4 // j ≠ i} => z.2 j.val / z.2 i)) v :=
    contDiffAt_pi.mpr (fun j => (hCoord j.val).div (hCoord i) hv)
  exact (hCoord i).prodMk (contDiff_fst.contDiffAt.prodMk
    ((realProjectivePivotCoordinates i).contDiff.comp_contDiffAt v hRatio))

theorem normalizationRealBlowupPositiveSheet_coordinates (p : F) (i : Fin 4) (x : normalizationRealBlowupPositiveSheet p i) :
    (normalizationRealBlowupPartialChart p i (Sum.inl (normalizationRealBlowupPositiveSheetOrbit p i x))).val =
      normalizationRealBlowupPositiveCoordinates i (normalizationComplexCylinderReflectionChart p x.val) := by
  obtain ⟨w, hw, y, hy, hY⟩ := normalizationRealBlowupPositiveCoordinates_param p i x.val x.property.1 x.property.2
  have hEq : y = normalizationRealBlowupPositiveSheetOrbit p i x := Subtype.ext hY
  rw [hEq] at hy
  rw [← hy, normalizationRealBlowupPartialChart_apply_param]
  exact hw

/-- Continuity of a free-orbit chart follows through its open
positive-sheet projection. -/
theorem normalizationRealBlowupFreeToPartialChart_continuousOn (p : F) (i : Fin 4) :
    ContinuousOn (fun y : O => normalizationRealBlowupPartialChart p i (Sum.inl y))
      (Sum.inl ⁻¹' normalizationRealBlowupChartSource p i) := by
  let S : Set O := Sum.inl ⁻¹' normalizationRealBlowupChartSource p i
  let T := normalizationRealBlowupPositiveSheet p i
  let m := normalizationRealBlowupPositiveSheetOrbit p i
  have hRange : range m = S := normalizationRealBlowupPositiveSheetOrbit_range p i
  let π (x : T) : S := ⟨m x, hRange ▸ mem_range_self x⟩
  have hC : Continuous π := (normalizationRealBlowupPositiveSheetOrbit_continuous p i).subtype_mk _
  have hO : IsOpenMap π := by
    intro K hK
    have hEq : π '' K = Subtype.val ⁻¹' (m '' K) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, he⟩
        exact ⟨x, hx, Subtype.ext he⟩
    rw [hEq]
    exact ((normalizationRealBlowupPositiveSheetOrbit_isOpenMap p i) K hK).preimage continuous_subtype_val
  have hS : Surjective π := by
    intro y
    have hy : y.val ∈ range m := hRange.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  have hQ := hO.isQuotientMap hC hS
  let f (y : S) : H := normalizationRealBlowupPartialChart p i (Sum.inl y.val)
  have hCont : Continuous (fun x : T => (f (π x)).val) := by
    have hEq : (fun x : T => (f (π x)).val) =
        fun x : T => normalizationRealBlowupPositiveCoordinates i (normalizationComplexCylinderReflectionChart p x.val) :=
      funext (normalizationRealBlowupPositiveSheet_coordinates p i)
    rw [hEq]
    have hChart : Continuous (fun x : T => normalizationComplexCylinderReflectionChart p x.val) :=
      continuousOn_univ.mp ((normalizationComplexCylinderReflectionChart p).continuousOn.comp
        continuous_subtype_val.continuousOn (fun x _ => x.property.1))
    apply continuous_iff_continuousAt.mpr
    intro x
    have hAt : ContinuousAt (fun y : T => normalizationComplexCylinderReflectionChart p y.val) x := hChart.continuousAt
    have hPos : 0 < (normalizationComplexCylinderReflectionChart p x.val).2 i := x.property.2
    exact ContinuousAt.comp (f := fun y : T => normalizationComplexCylinderReflectionChart p y.val) (x := x)
      (normalizationRealBlowupPositiveCoordinates_contDiffAt i (normalizationComplexCylinderReflectionChart p x.val)
        hPos.ne').continuousAt hAt
  have hComp : Continuous (f ∘ π) := Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr hCont
  exact continuousOn_iff_continuous_domRestrict.mpr (hQ.continuous_iff.mpr hComp)

theorem normalizationRealBlowupFreeToPartialChart_overlap_isOpen (p : F) (i : Fin 4) :
    IsOpen (Sum.inl ⁻¹' normalizationRealBlowupChartSource p i : Set O) := by
  rw [← normalizationRealBlowupPositiveSheetOrbit_range p i, ← image_univ]
  exact (normalizationRealBlowupPositiveSheetOrbit_isOpenMap p i) _ isOpen_univ

/-- The overlap with the free model consists exactly of the positive
radius portion of the half-space chart target. -/
theorem normalizationRealBlowupPartialToFree_overlap (p : F) (i : Fin 4) :
    ((normalizationRealBlowupPartialChart p i).symm.trans normalizationRealBlowupFreePartialChart).source =
      (normalizationRealBlowupPartialChart p i).target ∩ {w : H | 0 < w.val.1} := by
  ext w
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    by_contra hNeg
    have hr : w.val.1 = 0 := le_antisymm (le_of_not_gt hNeg) w.property
    have hMem : (normalizationRealBlowupPartialChart p i).symm w ∈ range (Sum.inl : O → X) := h.2
    rw [normalizationRealBlowupPartialChart_symm p i w h.1, normalizationRealBlowupParam_zero p i _ hr] at hMem
    obtain ⟨y, hy⟩ := hMem
    contradiction
  · rintro ⟨hw, hr⟩
    refine ⟨hw, ?_⟩
    change (normalizationRealBlowupPartialChart p i).symm w ∈ range (Sum.inl : O → X)
    rw [normalizationRealBlowupPartialChart_symm p i w hw]
    obtain ⟨y, hy, _⟩ := normalizationRealBlowupParam_nonzero p i ⟨w.val, hw⟩ hr.ne'
    exact ⟨y, hy.symm⟩

theorem normalizationRealBlowupPartialToFree_overlap_isOpen (p : F) (i : Fin 4) :
    IsOpen (((normalizationRealBlowupPartialChart p i).symm.trans normalizationRealBlowupFreePartialChart).source) := by
  rw [normalizationRealBlowupPartialToFree_overlap]
  exact (normalizationRealBlowupChartTarget_isOpen p i).inter
    (show IsOpen ((fun w : H => w.val.1) ⁻¹' Ioi (0 : ℝ)) from
      isOpen_Ioi.preimage (continuous_fst.comp continuous_subtype_val))

/-- In the other direction the free coordinate is the original orbit
of the ordinary continuous blow-down representative. -/
theorem normalizationRealBlowupPartialToFree_continuousOn (p : F) (i : Fin 4) :
    ContinuousOn ((normalizationRealBlowupPartialChart p i).symm.trans normalizationRealBlowupFreePartialChart)
      ((normalizationRealBlowupPartialChart p i).symm.trans normalizationRealBlowupFreePartialChart).source := by
  let e := (normalizationRealBlowupPartialChart p i).symm.trans normalizationRealBlowupFreePartialChart
  have hRep : ContinuousOn (fun w : H => normalizationRealBlowupRepresentative p i w.val) e.source :=
    (normalizationComplexCylinderReflectionChart p).symm.continuousOn.comp
      ((realNormalBlowupAmbientPoint_contDiff i).continuous.comp continuous_subtype_val).continuousOn
      (fun _ hw => hw.1.2)
  have hCont := normalizationComplexCylinderOrbitProjection_continuous.comp_continuousOn hRep
  apply Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
  apply hCont.congr
  intro w hw
  have hr := (normalizationRealBlowupPartialToFree_overlap p i ▸ hw).2
  obtain ⟨y, hy, hY⟩ := normalizationRealBlowupParam_nonzero p i ⟨w.val, hw.1⟩ hr.ne'
  change (normalizationRealBlowupFreePartialChart ((normalizationRealBlowupPartialChart p i).symm w)).val = _
  rw [normalizationRealBlowupPartialChart_symm p i w hw.1, hy]
  exact hY

end

end Uniruledness.AbelianCover
