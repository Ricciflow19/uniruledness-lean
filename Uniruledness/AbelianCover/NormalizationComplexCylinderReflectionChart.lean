import Uniruledness.AbelianCover.NormalizationRealBlowupTransition
import Uniruledness.AbelianCover.NormalizationComplexCylinderOrbit

/-!
# Actual local coordinates of the compact normalization cylinder
-/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev X := NormalizationComplexCylinder
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev A := U × V
private abbrev L := realProjectivePivotSplit 0

/-- The time coordinate in the real split normal model. -/
def normalizationRealCylinderTime (w : A) : ℝ := (L.symm w.2).1

theorem normalizationRealCylinderTime_continuous : Continuous normalizationRealCylinderTime :=
  continuous_fst.comp (L.symm.continuous.comp continuous_snd)

/-- Actual cylinder charts on the interior time interval, containing
all the fixed points. -/
def normalizationComplexCylinderReflectionChart (p : F) : OpenPartialHomeomorph X A := by
  classical
  let C := (normalizationRealReflectionChart p).ambientChart
  let S : Set X := Prod.fst ⁻¹' C.source ∩ (fun x : X => x.2.val) ⁻¹' Ioo (-1 : ℝ) 1
  let T : Set A := normalizationRealCylinderAmbient ⁻¹' C.target ∩ normalizationRealCylinderTime ⁻¹' Ioo (-1 : ℝ) 1
  let f (x : X) : A := ((C x.1).1, L (x.2.val, (C x.1).2))
  let g (w : A) : X := (C.symm (normalizationRealCylinderAmbient w),
    if ht : normalizationRealCylinderTime w ∈ Icc (-1 : ℝ) 1 then ⟨normalizationRealCylinderTime w, ht⟩ else ⟨0, by norm_num⟩)
  have hF (x : X) : normalizationRealCylinderAmbient (f x) = C x.1 := by
    simp [normalizationRealCylinderAmbient, f]
  have hT (x : X) : normalizationRealCylinderTime (f x) = x.2.val := by
    simp [normalizationRealCylinderTime, f]
  have hTime (w : A) (hw : w ∈ T) : normalizationRealCylinderTime w ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hw.2
  have hg (w : A) (hw : w ∈ T) : (g w).2.val = normalizationRealCylinderTime w := by
    simp only [g, dite_eq_left (hTime w hw)]
  refine
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := (C.open_source.preimage continuous_fst).inter (isOpen_Ioo.preimage
        (continuous_subtype_val.comp continuous_snd))
      open_target := (C.open_target.preimage normalizationRealCylinderAmbient_contDiff.continuous).inter
        (isOpen_Ioo.preimage normalizationRealCylinderTime_continuous)
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x hx
    change normalizationRealCylinderAmbient (f x) ∈ C.target ∧ normalizationRealCylinderTime (f x) ∈ Ioo (-1 : ℝ) 1
    rw [hF, hT]
    exact ⟨C.map_source hx.1, hx.2⟩
  · intro w hw
    change C.symm (normalizationRealCylinderAmbient w) ∈ C.source ∧ (g w).2.val ∈ Ioo (-1 : ℝ) 1
    rw [hg w hw]
    exact ⟨C.map_target hw.1, hw.2⟩
  · intro x hx
    have hfT : f x ∈ T := by
      change normalizationRealCylinderAmbient (f x) ∈ C.target ∧ normalizationRealCylinderTime (f x) ∈ Ioo (-1 : ℝ) 1
      rw [hF, hT]
      exact ⟨C.map_source hx.1, hx.2⟩
    apply Prod.ext
    · change C.symm (normalizationRealCylinderAmbient (f x)) = x.1
      rw [hF, C.left_inv hx.1]
    · exact Subtype.ext ((hg (f x) hfT).trans (hT x))
  · intro w hw
    change ((C (C.symm (normalizationRealCylinderAmbient w))).1,
      L ((g w).2.val, (C (C.symm (normalizationRealCylinderAmbient w))).2)) = w
    rw [hg w hw, C.right_inv hw.1]
    change (w.1, L ((L.symm w.2).1, (L.symm w.2).2)) = _
    exact Prod.ext rfl (L.apply_symm_apply _)
  · have hC : ContinuousOn (fun x : X => C x.1) S :=
      C.continuousOn.comp continuous_fst.continuousOn (fun _ hx => hx.1)
    exact (continuous_fst.comp_continuousOn hC).prodMk
      (L.continuous.comp_continuousOn ((continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
        (continuous_snd.comp_continuousOn hC)))
  · have hBase : ContinuousOn (fun w : A => (g w).1) T :=
      C.symm.continuousOn.comp normalizationRealCylinderAmbient_contDiff.continuous.continuousOn (fun _ hw => hw.1)
    have hTimeCont : ContinuousOn (fun w : A => (g w).2.val) T :=
      normalizationRealCylinderTime_continuous.continuousOn.congr (fun w hw => hg w hw)
    have hTimeSub : ContinuousOn (fun w : A => (g w).2) T :=
      Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr hTimeCont
    exact hBase.prodMk hTimeSub

theorem normalizationComplexCylinderReflectionChart_source (p : F) (x : X) :
    x ∈ (normalizationComplexCylinderReflectionChart p).source ↔
      x.1 ∈ (normalizationRealReflectionChart p).ambientChart.source ∧ x.2.val ∈ Ioo (-1 : ℝ) 1 :=
  Iff.rfl

theorem normalizationComplexCylinderReflectionChart_target (p : F) (w : A) :
    w ∈ (normalizationComplexCylinderReflectionChart p).target ↔
      normalizationRealCylinderAmbient w ∈ (normalizationRealReflectionChart p).ambientChart.target ∧
        normalizationRealCylinderTime w ∈ Ioo (-1 : ℝ) 1 :=
  Iff.rfl

theorem normalizationComplexCylinderReflectionChart_apply (p : F) (x : X) :
    normalizationComplexCylinderReflectionChart p x =
      (((normalizationRealReflectionChart p).ambientChart x.1).1,
        L (x.2.val, ((normalizationRealReflectionChart p).ambientChart x.1).2)) :=
  rfl

theorem normalizationComplexCylinderReflectionChart_symm_apply (p : F) (w : A)
    (hw : w ∈ (normalizationComplexCylinderReflectionChart p).target) :
    ((normalizationComplexCylinderReflectionChart p).symm w).1 =
      (normalizationRealReflectionChart p).ambientChart.symm (normalizationRealCylinderAmbient w) ∧
    ((normalizationComplexCylinderReflectionChart p).symm w).2.val = normalizationRealCylinderTime w := by
  refine ⟨rfl, ?_⟩
  have h : normalizationRealCylinderTime w ∈ Icc (-1 : ℝ) 1 :=
    Ioo_subset_Icc_self ((normalizationComplexCylinderReflectionChart_target p w).mp hw).2
  change (if ht : normalizationRealCylinderTime w ∈ Icc (-1 : ℝ) 1 then
    (⟨normalizationRealCylinderTime w, ht⟩ : Icc (-1 : ℝ) 1) else ⟨0, by norm_num⟩).val = _
  simp only [dite_eq_left h]

/-- Sign reversal in the homogeneous normal coordinates is the actual
cylinder involution on the entire local chart. -/
theorem normalizationComplexCylinderReflectionChart_reflection (p : F) (x : X)
    (hx : x ∈ (normalizationComplexCylinderReflectionChart p).source) :
    normalizationComplexCylinderReflection x ∈ (normalizationComplexCylinderReflectionChart p).source ∧
      normalizationComplexCylinderReflectionChart p (normalizationComplexCylinderReflection x) =
        ((normalizationComplexCylinderReflectionChart p x).1, -(normalizationComplexCylinderReflectionChart p x).2) := by
  let C := normalizationRealReflectionChart p
  have hx' := (normalizationComplexCylinderReflectionChart_source p x).mp hx
  have hRef := C.ambientChart_reflection hx'.1
  refine ⟨?_, ?_⟩
  · apply (normalizationComplexCylinderReflectionChart_source p _).mpr
    refine ⟨hRef.1, ?_⟩
    change -x.2.val ∈ Ioo (-1 : ℝ) 1
    exact ⟨by linarith [hx'.2.2], by linarith [hx'.2.1]⟩
  · rw [normalizationComplexCylinderReflectionChart_apply p x, normalizationComplexCylinderReflectionChart_apply]
    change ((C.ambientChart (normalizationComplexConjugation x.1)).1,
      L (-x.2.val, (C.ambientChart (normalizationComplexConjugation x.1)).2)) =
      ((C.ambientChart x.1).1, -L (x.2.val, (C.ambientChart x.1).2))
    rw [hRef.2]
    exact Prod.ext rfl (map_neg L (x.2.val, (C.ambientChart x.1).2))

/-- The local normal coordinate vanishes exactly on the fixed locus. -/
theorem normalizationComplexCylinderReflectionChart_fixed_iff (p : F) (x : X)
    (hx : x ∈ (normalizationComplexCylinderReflectionChart p).source) :
    normalizationComplexCylinderReflection x = x ↔ (normalizationComplexCylinderReflectionChart p x).2 = 0 := by
  have h := normalizationComplexCylinderReflectionChart_reflection p x hx
  constructor
  · intro hFix
    rw [hFix] at h
    have h' := congrArg Prod.snd h.2
    funext i
    have he := congrFun h' i
    change (normalizationComplexCylinderReflectionChart p x).2 i = -((normalizationComplexCylinderReflectionChart p x).2 i) at he
    change (normalizationComplexCylinderReflectionChart p x).2 i = 0
    linarith
  · intro hZero
    apply (normalizationComplexCylinderReflectionChart p).injOn h.1 hx
    rw [h.2, hZero, neg_zero]
    exact Prod.ext rfl hZero.symm

/-- Between actual cylinder charts the change of ordinary coordinates
is the previously verified smooth reflection transition. -/
theorem normalizationComplexCylinderReflectionChart_transition (p q : F) (w : A)
    (hw : w ∈ ((normalizationComplexCylinderReflectionChart p).symm.trans
      (normalizationComplexCylinderReflectionChart q)).source) :
    (normalizationComplexCylinderReflectionChart q) ((normalizationComplexCylinderReflectionChart p).symm w) =
      normalizationRealCylinderTransition p q w := by
  have h := normalizationComplexCylinderReflectionChart_symm_apply p w hw.1
  rw [normalizationComplexCylinderReflectionChart_apply]
  unfold normalizationRealCylinderTransition
  rw [h.1, h.2]
  rfl

/-- In the interior time interval the actual cylinder overlap is
exactly the ordinary ambient reflection overlap. -/
theorem normalizationComplexCylinderReflectionChart_overlap_iff (p q : F) (w : A)
    (hw : w ∈ (normalizationComplexCylinderReflectionChart p).target) :
    (normalizationComplexCylinderReflectionChart p).symm w ∈ (normalizationComplexCylinderReflectionChart q).source ↔
      w ∈ normalizationRealCylinderTransitionDomain p q := by
  have h := normalizationComplexCylinderReflectionChart_symm_apply p w hw
  rw [normalizationComplexCylinderReflectionChart_source, h.1, h.2]
  have hTarget := (normalizationComplexCylinderReflectionChart_target p w).mp hw
  change (_ ∧ _) ↔ (normalizationRealCylinderAmbient w ∈ (normalizationRealReflectionChart p).ambientChart.target ∧
    (normalizationRealReflectionChart p).ambientChart.symm (normalizationRealCylinderAmbient w) ∈
      (normalizationRealReflectionChart q).ambientChart.source)
  exact ⟨fun hx => ⟨hTarget.1, hx.1⟩, fun hx => ⟨hx.2, hTarget.2⟩⟩

end

end Uniruledness.AbelianCover
