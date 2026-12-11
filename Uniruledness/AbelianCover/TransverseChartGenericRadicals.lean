import Uniruledness.AbelianCover.ExplicitBranchProjectiveGenericCoordinates
import Uniruledness.AbelianCover.ExplicitKummerGenericEquationFrames
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth

/-!
# The rational value of each normalized root in a transverse branch chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance transverseProjectiveBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart K i)

theorem ExplicitBranchTransverseChart.polyRestriction_isOpenImmersion :
    IsOpenImmersion (Spec.map C.polyRestriction) := by
  letI : IsOpenImmersion (Spec.map C.polyRestriction ≫ hBranchPolynomialChart K i) :=
    C.polyRestriction_comp.symm ▸ C.chartOpenImmersion
  exact IsOpenImmersion.of_comp (Spec.map C.polyRestriction) (hBranchPolynomialChart K i)

private theorem transverseBranchSections_functionField :
    letI := C.chartOpenImmersion
    letI := C.sourceNonempty
    (affineChartFunctionFieldMap C.chart).hom ∘ C.branchSections = hBranchFunctionFieldValue K i := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI := ExplicitBranchTransverseChart.polyRestriction_isOpenImmersion K C
  have he := affineChartFunctionFieldMap_restrict (hBranchPolynomialChart K i)
    C.polyRestriction C.chart C.polyRestriction_comp
  funext b
  rw [C.branchSections_eq]
  exact (congrArg (fun f : CommRingCat.of (MvPolynomial (Fin 3) K) ⟶ F K =>
    f (hBranchPolynomialSection K i b)) he).trans (hBranchPolynomialSection_functionField K i b)

/-- The canonical generic equivalence for a transverse chart, obtained
from the polynomial equations of its original maximal toric chart. -/
def ExplicitBranchTransverseChart.projectiveGenericEquiv {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    letI := C.chartOpenImmersion
    letI := C.sourceNonempty
    BranchAlgebra ((affineChartFunctionFieldMap C.chart).hom ∘ C.branchSections) ≃ₐ[F K] L K := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  exact hBranchGenericFiberAtEquations K i _ (transverseBranchSections_functionField K C) hζ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local cubic coordinate at a transverse chart has the prescribed
homogeneous radical ratio at the common generic point. -/
theorem ExplicitBranchTransverseChart.projectiveGenericEquiv_root
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (j : Fin 3) :
    letI := C.chartOpenImmersion
    letI := C.sourceNonempty
    let f := (affineChartFunctionFieldMap C.chart).hom
    let s := C.branchSections
    let w := hBranchProjectiveGenericCoordinates K hζ
    ExplicitBranchTransverseChart.projectiveGenericEquiv K C hζ
        (branchAlgebraMap f s
          (branchCubicQuotientRelabelEquiv s C.perm C.denominator C.denominator_eq
            (branchQuotientRoot (s ∘ C.perm) j))) =
      w (C.perm j.castSucc) / w (C.perm 3) := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  let f := (affineChartFunctionFieldMap C.chart).hom
  let s := C.branchSections
  let s₀ := hBranchFunctionFieldValue K i
  let u := Units.mk0 (s₀ (C.perm 3)) (hBranchFunctionFieldValue_ne_zero K i (C.perm 3))
  have hField : f ∘ s = s₀ := transverseBranchSections_functionField K C
  have hU : C.denominator.map f.toMonoidHom = u := by
    apply Units.ext
    change f (C.denominator : C.ring) = s₀ (C.perm 3)
    exact (congrArg f C.denominator_eq).symm.trans (congrFun hField (C.perm 3))
  have hC : f (↑C.denominator⁻¹ : C.ring) = (↑u⁻¹ : F K) :=
    congrArg (fun v : (F K)ˣ => (↑v⁻¹ : F K)) hU
  change ExplicitBranchTransverseChart.projectiveGenericEquiv K C hζ
    (branchAlgebraMap f s (branchCubicQuotientRelabelEquiv s C.perm C.denominator C.denominator_eq
      (branchQuotientRoot (s ∘ C.perm) j))) = _
  rw [branchCubicQuotientRelabelEquiv_root, branchAlgebraRelabelEquiv_symm_radical, branchAlgebraMap_basis, hC]
  have h := hBranchGenericFiberEquiv_relabelRadical K hζ i C.perm j
  dsimp only at h
  rw [branchAlgebraRelabelEquiv_symm_radical] at h
  exact h

end

end Uniruledness.AbelianCover
