import Uniruledness.AbelianCover.ExplicitNormalizationFaceDeckAction
import Uniruledness.AbelianCover.BranchAlgebraGround

/-!
# The common function field of the explicit polynomial charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance polynomialBranchBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev A := MvPolynomial (Fin 3) K
private abbrev F := (toricScheme K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance polynomialBranchBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

/-- The polynomial chart coordinate map into the toric function field. -/
def hBranchPolynomialFieldMap (i : MaximalChart) : A K →+* F K :=
  (affineChartFunctionFieldMap (hBranchPolynomialChart K i)).hom

/-- The actual fraction-field algebra structure of a polynomial chart. -/
abbrev hBranchPolynomialFieldAlgebra (i : MaximalChart) : Algebra (A K) (F K) :=
  (hBranchPolynomialFieldMap K i).toAlgebra

theorem hBranchPolynomialField_isFractionRing (i : MaximalChart) :
    letI := hBranchPolynomialFieldAlgebra K i
    IsFractionRing (A K) (F K) :=
  affineChartFunctionFieldMap_isFractionRing (hBranchPolynomialChart K i)

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The embeddings of all polynomial charts agree on ground constants. -/
theorem hBranchPolynomialFieldMap_constant (i : MaximalChart) (c : K) :
    hBranchPolynomialFieldMap K i (algebraMap K (A K) c) = hBranchGroundFieldMap K c := by
  let e := maximalChartRingEquiv K i
  let p := CommRingCat.ofHom e.toRingHom
  let I := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  letI : IsOpenImmersion (Spec.map p) := inferInstanceAs (IsOpenImmersion I.hom)
  letI : IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i
  let s := maximalFace i
  letI : IsOpenImmersion (toricFaceInclusion K s) := toricFaceInclusion_isOpenImmersion K s
  have h := ConcreteCategory.congr_hom
    (affineChartFunctionFieldMap_restrict (maximalChartInclusion K i) p (hBranchPolynomialChart K i) rfl)
    (algebraMap K (ChartRing K (chartFacets i)) c)
  change hBranchPolynomialFieldMap K i (e (algebraMap K (ChartRing K (chartFacets i)) c)) =
      (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
        (algebraMap K (ChartRing K s.val) c) at h
  rw [e.commutes] at h
  exact h.trans (hBranchFaceFunctionFieldMap_constant K s c)

theorem hBranchPolynomialFieldScalarTower (i : MaximalChart) :
    letI := hBranchPolynomialFieldAlgebra K i
    IsScalarTower K (A K) (F K) := by
  letI := hBranchPolynomialFieldAlgebra K i
  exact IsScalarTower.of_algebraMap_eq (fun c => (hBranchPolynomialFieldMap_constant K i c).symm)

variable [CharZero (F K)]

/-- The generic branch model of each polynomial chart is the specified
Kummer extension. -/
def hBranchPolynomialGenericFiberEquiv (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    BranchAlgebra (hBranchPolynomialFieldMap K i ∘ hBranchPolynomialSection K i) ≃ₐ[F K] L K := by
  rw [show hBranchPolynomialFieldMap K i ∘ hBranchPolynomialSection K i = hBranchFunctionFieldValue K i from
    funext (hBranchPolynomialSection_functionField K i)]
  exact hBranchGenericFiberEquiv K i hζ

end

end Uniruledness.AbelianCover
