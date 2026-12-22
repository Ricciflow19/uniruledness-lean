import Uniruledness.AbelianCover.RealNormalBlowupCompactCoordinates
import Uniruledness.AbelianCover.NormalizationRealBlowupHausdorff

/-!
# Compact preimages of closed sets in a reflection-chart orbit patch
-/

namespace Uniruledness.AbelianCover

open Bundle Function Filter Set Topology Uniruledness.AppendixA
open scoped Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev A := U × V
private abbrev B := ℝ × (U × U)
private abbrev H := RealNormalBlowupHalfSpace
private abbrev Y := NormalizationComplexCylinder
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev Q := NormalizationComplexCylinderOrbit
private abbrev X := NormalizationRealCylinderBlowup
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev Z := normalizationRealNormalProjectiveCore
private abbrev orbitMap := normalizationComplexCylinderOrbitProjection

local instance realBlowupCompactFiberNonempty : Nonempty P := ⟨realProjectiveCoordinateMap 0 0⟩

/-- The open orbit patch of one reflection chart is saturated under
the actual cylinder involution. -/
def normalizationRealBlowupOrbitPatch (p : F) : Set Q :=
  orbitMap '' (normalizationComplexCylinderReflectionChart p).source

theorem normalizationRealBlowupOrbitPatch_isOpen (p : F) :
    IsOpen (normalizationRealBlowupOrbitPatch p) :=
  normalizationComplexCylinderOrbitProjection_isOpenMap _ (normalizationComplexCylinderReflectionChart p).open_source

theorem normalizationRealBlowupOrbitPatch_preimage (p : F) :
    orbitMap ⁻¹' normalizationRealBlowupOrbitPatch p = (normalizationComplexCylinderReflectionChart p).source := by
  change (involutionOrbitMap normalizationComplexCylinderReflection normalizationComplexCylinderReflection_involutive) ⁻¹'
    ((involutionOrbitMap normalizationComplexCylinderReflection normalizationComplexCylinderReflection_involutive) ''
      (normalizationComplexCylinderReflectionChart p).source) = _
  rw [involutionOrbitMap_preimage_image normalizationComplexCylinderReflection
    normalizationComplexCylinderReflection_involutive]
  apply union_eq_left.mpr
  intro x hx
  have h := (normalizationComplexCylinderReflectionChart_reflection p
    (normalizationComplexCylinderReflection x) hx).1
  rw [normalizationComplexCylinderReflection_involutive] at h
  exact h

theorem normalizationRealBlowupOrbitPatch_mem_fixed (p : F) :
    normalizationRealCylinderFixedOrbit p ∈ normalizationRealBlowupOrbitPatch p := by
  refine ⟨normalizationRealCylinderFixedInclusion p, ?_, rfl⟩
  apply (normalizationComplexCylinderReflectionChart_source p _).mpr
  exact ⟨(normalizationRealReflectionChart p).ambientChart_center_mem, by norm_num [normalizationRealCylinderFixedInclusion]⟩

/-- If a free representative lies in the reflection chart, choose
the sign and maximal pivot so that its radius is positive and
all ratios are bounded by one. -/
theorem normalizationRealBlowupPositiveMaximalRepresentative (p : F) (x : Y)
    (hx : x ∈ (normalizationComplexCylinderReflectionChart p).source)
    (hFree : normalizationComplexCylinderReflection x ≠ x) :
    ∃ (y : Y) (i : Fin 4), y ∈ (normalizationComplexCylinderReflectionChart p).source ∧
      orbitMap y = orbitMap x ∧ 0 < (normalizationComplexCylinderReflectionChart p y).2 i ∧
      ‖(normalizationRealBlowupPositiveCoordinates i (normalizationComplexCylinderReflectionChart p y)).2.2‖ ≤ 1 := by
  let e := normalizationComplexCylinderReflectionChart p
  have hN : (e x).2 ≠ 0 := fun h => hFree ((normalizationComplexCylinderReflectionChart_fixed_iff p x hx).mpr h)
  obtain ⟨i, hi, hMax⟩ := realProjective_exists_maximum_pivot (e x).2 hN
  have hNZ : (e x).2 i ≠ 0 := fun h => (ne_of_gt hi) (by simp [h])
  rcases lt_or_gt_of_ne hNZ with hNeg | hPos
  · have hRef := normalizationComplexCylinderReflectionChart_reflection p x hx
    let y := normalizationComplexCylinderReflection x
    have hY : (e y).2 = -(e x).2 := congrArg Prod.snd hRef.2
    have hP : 0 < (e y).2 i := by rw [hY]; exact neg_pos.mpr hNeg
    have hHi : 0 < |(e y).2 i| := abs_pos.mpr hP.ne'
    have hMax' (j : Fin 4) : |(e y).2 j| ≤ |(e y).2 i| := by
      rw [hY]
      simpa only [Pi.neg_apply, abs_neg] using hMax j
    exact ⟨y, i, hRef.1, involutionOrbitMap_involution _ _ x, hP,
      realProjectivePivotCoordinates_norm_le_one (e y).2 i hHi hMax'⟩
  · exact ⟨x, i, hx, rfl, hPos, realProjectivePivotCoordinates_norm_le_one (e x).2 i hi hMax⟩

/-- The coordinate map of a fixed cylinder point in the reflection
chart is its real fixed coordinate and the zero normal coordinate. -/
theorem normalizationRealBlowupFixedInclusion_chart (p z : F)
    (hz : z ∈ (normalizationRealReflectionChart p).fixedChart.source) :
    normalizationComplexCylinderReflectionChart p (normalizationRealCylinderFixedInclusion z) =
      ((normalizationRealReflectionChart p).fixedChart z, (0 : V)) := by
  rw [normalizationComplexCylinderReflectionChart_apply]
  have hZero := ((normalizationRealReflectionChart p).ambientChart_real_iff
    (show z.val ∈ (normalizationRealReflectionChart p).ambientChart.source from hz)).mp z.property
  change ((normalizationRealReflectionChart p).fixedChart z,
    realProjectivePivotSplit 0 ((0 : ℝ), ((normalizationRealReflectionChart p).ambientChart z.val).2)) = _
  rw [hZero]
  simp

/-- The compact coordinates over a closed local orbit patch
come from the compact original cylinder preimage. -/
def normalizationRealBlowupCompactAmbient (p : F) (K : Set Q) : Set A :=
  normalizationComplexCylinderReflectionChart p '' (orbitMap ⁻¹' K)

theorem normalizationRealBlowupCompactAmbient_isCompact (p : F) (K : Set Q)
    (hK : IsClosed K) (hSub : K ⊆ normalizationRealBlowupOrbitPatch p) :
    IsCompact (normalizationRealBlowupCompactAmbient p K) := by
  letI := normalizationComplexCylinder_compactSpace
  have hPre : IsCompact (orbitMap ⁻¹' K) := (hK.preimage normalizationComplexCylinderOrbitProjection_continuous).isCompact
  have hSrc : orbitMap ⁻¹' K ⊆ (normalizationComplexCylinderReflectionChart p).source :=
    normalizationRealBlowupOrbitPatch_preimage p ▸ preimage_mono hSub
  exact hPre.image_of_continuousOn ((normalizationComplexCylinderReflectionChart p).continuousOn.mono hSrc)

theorem normalizationRealBlowupCompactAmbient_subset_target (p : F) (K : Set Q)
    (hSub : K ⊆ normalizationRealBlowupOrbitPatch p) :
    normalizationRealBlowupCompactAmbient p K ⊆ (normalizationComplexCylinderReflectionChart p).target := by
  rintro _ ⟨x, hx, rfl⟩
  have hSrc : x ∈ (normalizationComplexCylinderReflectionChart p).source :=
    normalizationRealBlowupOrbitPatch_preimage p ▸ (show x ∈ orbitMap ⁻¹' normalizationRealBlowupOrbitPatch p from hSub hx)
  exact (normalizationComplexCylinderReflectionChart p).map_source hSrc

private def compactChartDomain (p : F) (K : Set Q) (i : Fin 4) : Set H :=
  Subtype.val ⁻¹' realNormalBlowupCompactDomain (normalizationRealBlowupCompactAmbient p K) i

private theorem compactChartDomain_subset_target (p : F) (K : Set Q) (i : Fin 4)
    (hSub : K ⊆ normalizationRealBlowupOrbitPatch p) :
    compactChartDomain p K i ⊆ (normalizationRealBlowupChart p i).target := by
  intro w hw
  exact ⟨w.property, normalizationRealBlowupCompactAmbient_subset_target p K hSub hw.2.1⟩

/-- Each retained compact chart domain has compact image in the
actual global blow-up topology. -/
theorem normalizationRealBlowupCompactChartImage_isCompact (p : F) (K : Set Q) (i : Fin 4)
    (hK : IsClosed K) (hSub : K ⊆ normalizationRealBlowupOrbitPatch p) :
    IsCompact ((normalizationRealBlowupChart p i).symm '' compactChartDomain p K i) :=
  (realNormalBlowupCompactDomain_halfSpace_isCompact _ (normalizationRealBlowupCompactAmbient_isCompact p K hK hSub) i).image_of_continuousOn
    ((normalizationRealBlowupChart p i).symm.continuousOn.mono (compactChartDomain_subset_target p K i hSub))

/-- Every point in a retained compact chart lies over the prescribed
closed orbit subset. -/
theorem normalizationRealBlowupCompactChartImage_subset (p : F) (K : Set Q) (i : Fin 4)
    (hSub : K ⊆ normalizationRealBlowupOrbitPatch p) :
    (normalizationRealBlowupChart p i).symm '' compactChartDomain p K i ⊆ normalizationRealBlowupDown ⁻¹' K := by
  rintro _ ⟨w, hw, rfl⟩
  have hTarget := compactChartDomain_subset_target p K i hSub hw
  have h := normalizationRealBlowupDown_param p i ⟨w.val, hTarget⟩
  rw [← normalizationRealBlowupPartialChart_symm p i w hTarget] at h
  change normalizationRealBlowupDown ((normalizationRealBlowupPartialChart p i).symm w) ∈ K
  rw [h]
  obtain ⟨x, hx, hxEq⟩ := hw.2.1
  have hSrc : x ∈ (normalizationComplexCylinderReflectionChart p).source :=
    normalizationRealBlowupOrbitPatch_preimage p ▸ (show x ∈ orbitMap ⁻¹' normalizationRealBlowupOrbitPatch p from hSub hx)
  change orbitMap ((normalizationComplexCylinderReflectionChart p).symm (realNormalBlowupAmbientPoint i w.val)) ∈ K
  rw [← hxEq, (normalizationComplexCylinderReflectionChart p).left_inv hSrc]
  exact hx

set_option maxHeartbeats 18000000 in
/-- A local compact preimage is covered by the four maximal-pivot
compact coordinate domains, on both its free and exceptional parts. -/
theorem normalizationRealBlowupCompactChartImages_cover (p : F) (K : Set Q)
    (hSub : K ⊆ normalizationRealBlowupOrbitPatch p) :
    normalizationRealBlowupDown ⁻¹' K ⊆
      ⋃ i : Fin 4, (normalizationRealBlowupChart p i).symm '' compactChartDomain p K i := by
  intro z hz
  cases z with
  | inl y =>
    change y.val ∈ K at hz
    obtain ⟨x, hOrbit⟩ := normalizationComplexCylinderOrbitProjection_surjective y.val
    have hxK : orbitMap x ∈ K := by
      change normalizationComplexCylinderOrbitProjection x ∈ K
      rw [hOrbit]
      exact hz
    have hx : x ∈ (normalizationComplexCylinderReflectionChart p).source :=
      normalizationRealBlowupOrbitPatch_preimage p ▸ (show x ∈ orbitMap ⁻¹' normalizationRealBlowupOrbitPatch p from hSub hxK)
    have hFree : normalizationComplexCylinderReflection x ≠ x :=
      (normalizationComplexCylinderOrbitProjection_mem_free_iff x).mp (hOrbit.symm ▸ y.property)
    obtain ⟨xx, i, hSrc, hOrb, hPos, hBound⟩ :=
      normalizationRealBlowupPositiveMaximalRepresentative p x hx hFree
    let e := normalizationComplexCylinderReflectionChart p
    obtain ⟨w, hw, a, ha, hA⟩ := normalizationRealBlowupPositiveCoordinates_param p i xx hSrc hPos
    let w' : H := ⟨w.val, w.property.1⟩
    have hEq : a = y := Subtype.ext (hA.trans (hOrb.trans hOrbit))
    have hT : w' ∈ (normalizationRealBlowupChart p i).target := w.property
    have hW : w' ∈ compactChartDomain p K i := by
      refine ⟨w.property.1, ?_, hw.symm ▸ hBound⟩
      rw [hw, normalizationRealBlowupPositiveCoordinates_reconstruct i _ hPos.ne']
      refine ⟨xx, ?_, rfl⟩
      change orbitMap xx ∈ K
      rw [hOrb]
      change normalizationComplexCylinderOrbitProjection x ∈ K
      rw [hOrbit]
      exact hz
    refine mem_iUnion.mpr ⟨i, w', hW, ?_⟩
    change (normalizationRealBlowupPartialChart p i).symm w' = Sum.inl y
    rw [normalizationRealBlowupPartialChart_symm p i w' hT, ha, hEq]
  | inr z =>
    change normalizationRealCylinderFixedOrbit z.proj ∈ K at hz
    let x := normalizationRealCylinderFixedInclusion z.proj
    have hMem : x ∈ (normalizationComplexCylinderReflectionChart p).source :=
      normalizationRealBlowupOrbitPatch_preimage p ▸ (show x ∈ orbitMap ⁻¹' normalizationRealBlowupOrbitPatch p from hSub hz)
    have hFixed : z.proj ∈ (normalizationRealReflectionChart p).fixedChart.source :=
      ((normalizationComplexCylinderReflectionChart_source p x).mp hMem).1
    obtain ⟨v, hv, hV⟩ := realProjectivePoint_exists_rep (((Z.localTriv p) z).2)
    obtain ⟨i, hi, hMax⟩ := realProjective_exists_maximum_pivot v hv
    have hiNZ : v i ≠ 0 := fun h => (ne_of_gt hi) (by simp [h])
    have hPivot : ((Z.localTriv p) z).2 ∈ (realProjectiveThreeChart i).source := by
      rw [← hV, realProjectiveThreeChart_source]
      exact (realProjectivePoint_mem_coordinateChart_iff v hv i).mpr hiNZ
    have hZ : (Sum.inr z : X) ∈ (normalizationRealBlowupChart p i).source :=
      (normalizationRealBlowupExceptional_mem_chart_iff p i z).mpr ⟨hFixed, hPivot⟩
    let c := normalizationRealBlowupChart p i
    let w : H := c (Sum.inr z)
    have hw := normalizationRealBlowupPartialChart_exceptional_apply p i z hZ
    change w.val = (0, (normalizationRealReflectionChart p).fixedChart z.proj,
      realProjectiveThreeChart i ((Z.localTriv p) z).2) at hw
    have hW : w ∈ compactChartDomain p K i := by
      change w.val ∈ realNormalBlowupCompactDomain (normalizationRealBlowupCompactAmbient p K) i
      rw [hw]
      refine ⟨le_rfl, ?_, ?_⟩
      · have hAt : realNormalBlowupAmbientPoint i
            (0, (normalizationRealReflectionChart p).fixedChart z.proj,
              realProjectiveThreeChart i ((Z.localTriv p) z).2) =
            normalizationComplexCylinderReflectionChart p x := by
          rw [normalizationRealBlowupFixedInclusion_chart p z.proj hFixed]
          simp [realNormalBlowupAmbientPoint]
        rw [hAt]
        exact ⟨x, hz, rfl⟩
      · change ‖realProjectiveThreeChart i ((Z.localTriv p) z).2‖ ≤ 1
        rw [← hV, realProjectiveThreeChart_apply_rep v hv i hiNZ]
        exact realProjectivePivotCoordinates_norm_le_one v i hi hMax
    exact mem_iUnion.mpr ⟨i, w, hW, c.left_inv hZ⟩

/-- The inverse image of a closed set contained in one open reflection
orbit patch is compact in the real blow-up. -/
theorem normalizationRealBlowupDown_localCompactPreimage (p : F) (K : Set Q)
    (hK : IsClosed K) (hSub : K ⊆ normalizationRealBlowupOrbitPatch p) :
    IsCompact (normalizationRealBlowupDown ⁻¹' K) := by
  have hEq : normalizationRealBlowupDown ⁻¹' K =
      ⋃ i : Fin 4, (normalizationRealBlowupChart p i).symm '' compactChartDomain p K i :=
    Subset.antisymm (normalizationRealBlowupCompactChartImages_cover p K hSub)
      (iUnion_subset fun i => normalizationRealBlowupCompactChartImage_subset p K i hSub)
  rw [hEq]
  exact isCompact_iUnion (fun i => normalizationRealBlowupCompactChartImage_isCompact p K i hK hSub)

end

end Uniruledness.AbelianCover
