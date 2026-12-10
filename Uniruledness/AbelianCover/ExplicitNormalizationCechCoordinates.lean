import Uniruledness.AbelianCover.BranchAlgebraCechExactness
import Uniruledness.AbelianCover.ExplicitNormalizationFaceFrameChange
import Uniruledness.AbelianCover.ToricCechSectionCoordinates

/-!
# Actual normalization section coordinates over the toric Čech cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationCechBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private theorem cechFaceSubset {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i := fun a ha => mem_cechCommonRays.mp ha i hi

private theorem cechFacesSubset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun a ha => mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp ha i (h hi))

private theorem cechFacePreimage_eq (J : Finset MaximalChart) (hJ : J.Nonempty) :
    (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ toricFaceOpen K (cechCommonFace J hJ) =
      (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ J.inf (toricCechChartOpen K) :=
  congrArg (fun U => (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ U) (cechFaceOpen_eq K J hJ)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Sections of the actual normalization on a chart intersection, read in
one of the branch frames, are the explicit character algebra. -/
noncomputable def normalizationCechSectionEquiv (J : Finset MaximalChart) (hJ : J.Nonempty)
    (i : MaximalChart) (hi : i ∈ J) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    Γ(toricKummerCover K (hBranchRatio K),
      (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ J.inf (toricCechChartOpen K)) ≃+*
      BranchAlgebra (branchCechSections K J i hi) :=
  let N := toricKummerCover K (hBranchRatio K)
  let e := N.presheaf.mapIso (eqToIso (cechFacePreimage_eq K J hJ)).op
  e.commRingCatIsoToRingEquiv.trans
    (normalizationFaceSectionEquiv K i (cechCommonFace J hJ) (cechFaceSubset hi) hζ)

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction between actual normalization chart intersections is the
coefficient restriction in any frame that is present on both. -/
theorem normalizationCechSectionEquiv_restrict (J T : Finset MaximalChart)
    (hJ : J.Nonempty) (hT : T.Nonempty) (h : J ⊆ T) (i : MaximalChart) (hi : i ∈ J)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (x : Γ(toricKummerCover K (hBranchRatio K),
      (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ J.inf (toricCechChartOpen K))) :
    let N := toricKummerCover K (hBranchRatio K)
    let f := toricKummerCoverMap K (hBranchRatio K)
    normalizationCechSectionEquiv K T hT i (h hi) hζ
        (N.presheaf.map (homOfLE (f.preimage_mono (cechOpen_le K h))).op x) =
      branchCechRestrict K h i hi (normalizationCechSectionEquiv K J hJ i hi hζ x) := by
  let N := toricKummerCover K (hBranchRatio K)
  let f := toricKummerCoverMap K (hBranchRatio K)
  let s := cechCommonFace T hT
  let t := cechCommonFace J hJ
  have hOpen : toricFaceOpen K s ≤ toricFaceOpen K t := by
    change toricFaceOpen K (cechCommonFace T hT) ≤ toricFaceOpen K (cechCommonFace J hJ)
    rw [cechFaceOpen_eq K T hT, cechFaceOpen_eq K J hJ]
    exact cechOpen_le K h
  let r := (homOfLE (f.preimage_mono (cechOpen_le K h))).op
  let r' := (homOfLE (f.preimage_mono hOpen)).op
  let eJ := (eqToHom (cechFacePreimage_eq K J hJ)).op
  let eT := (eqToHom (cechFacePreimage_eq K T hT)).op
  have hRes : N.presheaf.map eT (N.presheaf.map r x) =
      N.presheaf.map r' (N.presheaf.map eJ x) := by
    have h₀ : r ≫ eT = eJ ≫ r' := Subsingleton.elim _ _
    calc
      _ = N.presheaf.map (r ≫ eT) x := by rw [N.presheaf.map_comp] <;> rfl
      _ = N.presheaf.map (eJ ≫ r') x := congrArg (fun p => N.presheaf.map p x) h₀
      _ = _ := by rw [N.presheaf.map_comp] <;> rfl
  change normalizationFaceSectionEquiv K i s (cechFaceSubset (h hi)) hζ
      (N.presheaf.map eT (N.presheaf.map r x)) = _
  rw [hRes]
  exact normalizationFaceSectionEquiv_restrict K i s t (cechFacesSubset h)
    (cechFaceSubset hi) hOpen hζ (N.presheaf.map eJ x)

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechSectionEquiv_changeFrame (J : Finset MaximalChart) (hJ : J.Nonempty)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ J)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (x : Γ(toricKummerCover K (hBranchRatio K),
      (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ J.inf (toricCechChartOpen K))) :
    normalizationCechSectionEquiv K J hJ i hi hζ x =
      branchCechChangeFrame K J i j hi hj (normalizationCechSectionEquiv K J hJ j hj hζ x) :=
  normalizationFaceSectionEquiv_changeFrame K i j (cechCommonFace J hJ)
    (cechFaceSubset hi) (cechFaceSubset hj) hζ
    ((toricKummerCover K (hBranchRatio K)).presheaf.map (eqToHom (cechFacePreimage_eq K J hJ)).op x)

end Uniruledness.AbelianCover
