import Uniruledness.AbelianCover.NormalizationRealNormalProjectiveBundle
import Uniruledness.AbelianCover.RealNormalBlowupCoordinates

/-!
# The actual cylinder reflection and its normal derivatives

The cylinder involution acts by simultaneous sign reversal on the
three imaginary coordinates and the time coordinate.
-/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev A := U × V
private abbrev B := U × U
private abbrev L := realProjectivePivotSplit 0

/-- The original three-dimensional ambient reflection coordinates,
with the time coordinate separated from the imaginary directions. -/
def normalizationRealCylinderAmbient (w : A) : B := (w.1, (L.symm w.2).2)

theorem normalizationRealCylinderAmbient_contDiff : ContDiff ℝ ∞ normalizationRealCylinderAmbient :=
  contDiff_fst.prodMk (contDiff_snd.comp (L.symm.contDiff.comp contDiff_snd))

/-- The ordinary ambient transition between cylinder charts. -/
def normalizationRealCylinderTransition (p q : F) (w : A) : A :=
  let z := (normalizationRealReflectionChart q).ambientChart
    ((normalizationRealReflectionChart p).ambientChart.symm (normalizationRealCylinderAmbient w))
  (z.1, L ((L.symm w.2).1, z.2))

/-- The open domain of an ordinary cylinder chart overlap. -/
def normalizationRealCylinderTransitionDomain (p q : F) : Set A :=
  normalizationRealCylinderAmbient ⁻¹' ((normalizationRealReflectionChart p).ambientChart.symm.trans
    (normalizationRealReflectionChart q).ambientChart).source

theorem normalizationRealCylinderTransitionDomain_isOpen (p q : F) :
    IsOpen (normalizationRealCylinderTransitionDomain p q) :=
  ((normalizationRealReflectionChart p).ambientChart.symm.trans
    (normalizationRealReflectionChart q).ambientChart).open_source.preimage
      normalizationRealCylinderAmbient_contDiff.continuous

theorem normalizationRealCylinderTransition_contDiffAt (p q : F) (w : A)
    (hw : w ∈ normalizationRealCylinderTransitionDomain p q) :
    ContDiffAt ℝ ∞ (normalizationRealCylinderTransition p q) w := by
  let C := normalizationRealReflectionChart p
  let D := normalizationRealReflectionChart q
  let G (v : A) := D.ambientChart (C.ambientChart.symm (normalizationRealCylinderAmbient v))
  have hG : ContDiffAt ℝ ∞ G w :=
    (C.ambientChart_transition_smoothAt D _ hw).comp w normalizationRealCylinderAmbient_contDiff.contDiffAt
  have hT : ContDiffAt ℝ ∞ (fun v : A => (L.symm v.2).1) w :=
    contDiff_fst.contDiffAt.comp w (L.symm.contDiff.contDiffAt.comp w contDiff_snd.contDiffAt)
  exact (contDiff_fst.contDiffAt.comp w hG).prodMk
    (L.contDiff.comp_contDiffAt w (hT.prodMk (contDiff_snd.contDiffAt.comp w hG)))

/-- The zero section lies in the cylinder overlap precisely when
the real fixed-locus coordinate does. -/
theorem normalizationRealCylinderTransition_zero_mem_iff (p q : F) (x : U) :
    (x, (0 : V)) ∈ normalizationRealCylinderTransitionDomain p q ↔
      x ∈ ((normalizationRealReflectionChart p).fixedChart.symm.trans
        (normalizationRealReflectionChart q).fixedChart).source := by
  let C := normalizationRealReflectionChart p
  let D := normalizationRealReflectionChart q
  have hA : normalizationRealCylinderAmbient (x, (0 : V)) = (x, 0) := by
    simp [normalizationRealCylinderAmbient]
  change normalizationRealCylinderAmbient (x, (0 : V)) ∈
    (C.ambientChart.symm.trans D.ambientChart).source ↔ _
  rw [hA]
  constructor
  · intro h
    have hx : x ∈ C.fixedChart.target := h.1
    refine ⟨hx, ?_⟩
    change (C.fixedChart.symm x).val ∈ D.ambientChart.source
    rw [C.fixedChart_symm_coe x hx]
    exact h.2
  · intro h
    refine ⟨h.1, ?_⟩
    change C.ambientChart.symm (x, 0) ∈ D.ambientChart.source
    have he : (C.fixedChart.symm x).val = C.ambientChart.symm (x, 0) :=
      C.fixedChart_symm_coe x h.1
    rw [← he]
    exact h.2

/-- The transition preserves the real zero section, with the
original fixed-chart change in its base component. -/
theorem normalizationRealCylinderTransition_zero (p q : F) (x : U)
    (hx : x ∈ ((normalizationRealReflectionChart p).fixedChart.symm.trans
      (normalizationRealReflectionChart q).fixedChart).source) :
    normalizationRealCylinderTransition p q (x, 0) =
      ((normalizationRealReflectionChart q).fixedChart ((normalizationRealReflectionChart p).fixedChart.symm x), 0) := by
  let C := normalizationRealReflectionChart p
  let D := normalizationRealReflectionChart q
  have hA : normalizationRealCylinderAmbient (x, (0 : V)) = (x, 0) := by simp [normalizationRealCylinderAmbient]
  have hEq : C.ambientChart.symm (x, 0) = (C.fixedChart.symm x).val :=
    (C.fixedChart_symm_coe x hx.1).symm
  have hZero := (D.ambientChart_real_iff (show (C.fixedChart.symm x).val ∈ D.ambientChart.source from hx.2)).mp
    (C.fixedChart.symm x).property
  change ((D.ambientChart (C.ambientChart.symm (normalizationRealCylinderAmbient (x, 0)))).1,
    L ((L.symm (0 : V)).1, (D.ambientChart (C.ambientChart.symm (normalizationRealCylinderAmbient (x, 0)))).2)) = _
  rw [hA, hEq, hZero]
  change (D.fixedChart (C.fixedChart.symm x), L ((L.symm (0 : V)).1, 0)) = _
  simp [C, D]

/-- The ordinary cylinder transition is equivariant with respect
to sign reversal of all four homogeneous normal coordinates. -/
theorem normalizationRealCylinderTransition_reflection (p q : F) (w : A)
    (hw : w ∈ normalizationRealCylinderTransitionDomain p q) :
    (w.1, -w.2) ∈ normalizationRealCylinderTransitionDomain p q ∧
      normalizationRealCylinderTransition p q (w.1, -w.2) =
        ((normalizationRealCylinderTransition p q w).1, -(normalizationRealCylinderTransition p q w).2) := by
  let C := normalizationRealReflectionChart p
  let D := normalizationRealReflectionChart q
  let z := C.ambientChart.symm (normalizationRealCylinderAmbient w)
  have hSrc : z ∈ C.ambientChart.source := C.ambientChart.map_target hw.1
  have hD : z ∈ D.ambientChart.source := hw.2
  have hC := C.ambientChart_reflection hSrc
  have hD' := D.ambientChart_reflection hD
  have hBack : C.ambientChart z = normalizationRealCylinderAmbient w := C.ambientChart.right_inv hw.1
  have hRef : C.ambientChart (normalizationComplexConjugation z) =
      normalizationRealCylinderAmbient (w.1, -w.2) := by
    rw [hC.2, hBack]
    simp [normalizationRealCylinderAmbient]
  have hTarget : normalizationRealCylinderAmbient (w.1, -w.2) ∈ C.ambientChart.target := by
    rw [← hRef]
    exact C.ambientChart.map_source hC.1
  have hInv : C.ambientChart.symm (normalizationRealCylinderAmbient (w.1, -w.2)) =
      normalizationComplexConjugation z := by
    rw [← hRef, C.ambientChart.left_inv hC.1]
  refine ⟨⟨hTarget, ?_⟩, ?_⟩
  · change C.ambientChart.symm (normalizationRealCylinderAmbient (w.1, -w.2)) ∈ D.ambientChart.source
    rw [hInv]
    exact hD'.1
  · unfold normalizationRealCylinderTransition
    rw [hInv, hD'.2]
    change ((D.ambientChart z).1, L ((L.symm (-w.2)).1, -(D.ambientChart z).2)) =
      ((D.ambientChart z).1, -L ((L.symm w.2).1, (D.ambientChart z).2))
    rw [map_neg]
    change ((D.ambientChart z).1, L (-(L.symm w.2).1, -(D.ambientChart z).2)) = _
    rw [← show -((L.symm w.2).1, (D.ambientChart z).2) =
      (-(L.symm w.2).1, -(D.ambientChart z).2) from rfl, map_neg]

set_option maxHeartbeats 10000000 in
/-- The homogeneous derivative on the normal fiber is the augmented
tangent transition of the real fixed locus. -/
theorem normalizationRealCylinderTransition_normalDerivative (p q : F) (x : U)
    (hx : x ∈ ((normalizationRealReflectionChart p).fixedChart.symm.trans
      (normalizationRealReflectionChart q).fixedChart).source) (n : V) :
    fderiv ℝ (normalizationRealCylinderTransition p q) (x, 0) (0, n) =
      (0, normalizationRealNormalLinearTransition p q
        ((normalizationRealReflectionChart p).fixedChart.symm x) n) := by
  let C := normalizationRealReflectionChart p
  let D := normalizationRealReflectionChart q
  let G (z : B) := D.ambientChart (C.ambientChart.symm z)
  let K : A →L[ℝ] B := (ContinuousLinearMap.fst ℝ U V).prod
    ((ContinuousLinearMap.snd ℝ ℝ U).comp (L.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ U V)))
  let t : A →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ U).comp
    (L.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ U V))
  let w : A := (x, 0)
  have hK : normalizationRealCylinderAmbient = K := rfl
  have hKw : K w = (x, 0) := by simp [K, w]
  have hDomain : w ∈ normalizationRealCylinderTransitionDomain p q :=
    (normalizationRealCylinderTransition_zero_mem_iff p q x).mpr hx
  have hOverlap : (x, (0 : U)) ∈ (C.ambientChart.symm.trans D.ambientChart).source := by
    change normalizationRealCylinderAmbient w ∈ (C.ambientChart.symm.trans D.ambientChart).source at hDomain
    rw [hK, hKw] at hDomain
    exact hDomain
  have hG : DifferentiableAt ℝ G (K w) := by
    rw [hKw]
    exact (C.ambientChart_transition_smoothAt D _ hOverlap).differentiableAt (by simp)
  let G' := (fderiv ℝ G (K w)).comp K
  have hG' : HasFDerivAt (fun v : A => G (K v)) G' w :=
    hG.hasFDerivAt.comp w K.hasFDerivAt
  have hBase := (ContinuousLinearMap.fst ℝ U U).hasFDerivAt.comp w hG'
  have hImag := (ContinuousLinearMap.snd ℝ U U).hasFDerivAt.comp w hG'
  have hNorm := L.hasFDerivAt.comp w (t.hasFDerivAt.prodMk hImag)
  have hD' := (hBase.prodMk hNorm).fderiv
  change fderiv ℝ (normalizationRealCylinderTransition p q) w = _ at hD'
  change fderiv ℝ (normalizationRealCylinderTransition p q) w (0, n) = _
  rw [hD']
  change ((G' (0, n)).1, L (t (0, n), (G' (0, n)).2)) = _
  have hKN : K (0, n) = (0, (L.symm n).2) := rfl
  have hG'Normal : G' (0, n) =
      (0, fderiv ℝ (fun y => D.fixedChart (C.fixedChart.symm y)) x (L.symm n).2) := by
    change fderiv ℝ G (K w) (K (0, n)) = _
    rw [hKw, hKN]
    exact normalizationRealReflectionChart_normalDerivative p q x hx (L.symm n).2
  rw [hG'Normal]
  change (0, L ((L.symm n).1, fderiv ℝ (fun y => D.fixedChart (C.fixedChart.symm y)) x (L.symm n).2)) =
    (0, L (normalizationRealNormalVectorCore.coordChange p q (C.fixedChart.symm x) (L.symm n)))
  rw [normalizationRealNormalVectorCore_coordChange]
  rw [C.fixedChart.right_inv hx.1]

end

end Uniruledness.AbelianCover
