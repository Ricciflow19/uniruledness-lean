import Uniruledness.AbelianCover.ExplicitBranchPolynomialFractionField
import Uniruledness.AbelianCover.ExplicitBranchLogCotangentLocalization

/-!
# The face restrictions of a maximal polynomial chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance polynomialFaceRestrictionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev A := MvPolynomial (Fin 3) K
private abbrev F := (toricScheme K).functionField

/-- Restriction from polynomial chart coordinates to the ring of a
containing chart's affine face. -/
def hBranchPolynomialToFace (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    A K →ₐ[K] ChartRing K s.val :=
  (restrictChartRing K hi).comp (maximalChartRingEquiv K i).symm.toAlgHom

/-- The polynomial denominator for the given principal face. -/
def hBranchPolynomialFaceDenominator (i : MaximalChart) (s : FanFace) : A K :=
  maximalChartRingEquiv K i (faceMonomial K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) s.val)

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
theorem hBranchPolynomialToFace_isLocalization (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) :
    letI := (hBranchPolynomialToFace K i s hi).toRingHom.toAlgebra
    IsLocalization.Away (hBranchPolynomialFaceDenominator K i s) (ChartRing K s.val) := by
  let e := maximalChartRingEquiv K i
  let m := faceMonomial K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) s.val
  let N := Submonoid.powers (e m)
  let M := Submonoid.powers m
  letI : Algebra (ChartRing K (chartFacets i)) (ChartRing K s.val) :=
    (restrictChartRing K hi).toRingHom.toAlgebra
  letI : IsLocalization M (ChartRing K s.val) :=
    faceIsLocalization K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) hi
  letI := (hBranchPolynomialToFace K i s hi).toRingHom.toAlgebra
  have h : N.map e.symm.toMonoidHom = M := by
    rw [show N = Submonoid.powers (e m) from rfl, Submonoid.map_powers]
    change Submonoid.powers (e.symm (e m)) = Submonoid.powers m
    rw [e.symm_apply_apply]
  exact IsLocalization.of_ringEquiv_left e.symm.toRingEquiv h (fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
theorem hBranchPolynomialToFace_injective (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) :
    Function.Injective (hBranchPolynomialToFace K i s hi) :=
  (restrictChartRing_injective K hi).comp (maximalChartRingEquiv K i).symm.injective

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
theorem hBranchPolynomialToFace_functionField (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) (x : A K) :
    branchLogFaceFieldMap K s (hBranchPolynomialToFace K i s hi x) =
      hBranchPolynomialFieldMap K i x := by
  let e := maximalChartRingEquiv K i
  let p := CommRingCat.ofHom e.toRingHom
  let I := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  letI : IsOpenImmersion (Spec.map p) := inferInstanceAs (IsOpenImmersion I.hom)
  letI : IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i
  have h₀ := DFunLike.congr_fun (hBranchFaceFunctionFieldMap K i s hi) (e.symm x)
  have h₁ := ConcreteCategory.congr_hom
    (affineChartFunctionFieldMap_restrict (maximalChartInclusion K i) p (hBranchPolynomialChart K i) rfl)
    (e.symm x)
  change hBranchPolynomialFieldMap K i (e (e.symm x)) = _ at h₁
  rw [e.apply_symm_apply] at h₁
  exact h₀.trans h₁.symm

set_option backward.isDefEq.respectTransparency false in
theorem hBranchPolynomialToFace_section (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) (j : Fin 4) :
    hBranchPolynomialToFace K i s hi (hBranchPolynomialSection K i j) =
      restrictChartRing K hi (hBranchChartSections K i j) := by
  let e := maximalChartRingEquiv K i
  change restrictChartRing K hi (e.symm (e (hBranchChartSections K i j))) = _
  rw [e.symm_apply_apply]

end

end Uniruledness.AbelianCover
