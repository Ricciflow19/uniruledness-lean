import Uniruledness.AbelianCover.ComplexCoverProductDimension
import Uniruledness.AbelianCover.NormalizationRationalLineProduct

/-!
# Dominant rational-line families on the complex threefold and its products
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

local instance complexRationalLineBaseIntegral : IsIntegral (toricScheme ℂ) :=
  toricScheme_isIntegral ℂ

private abbrev E := RatFunc (KummerField (branchScrollGenericCubicRatios ℂ))

/-- The explicit complex threefold is dominated by a principal open in
an affine-line family with an integral finite type coefficient algebra. -/
theorem hBranchComplexKummer_dominantRationalLineFamily :
    letI := hBranchToricFunctionField_charZero ℂ
    let z := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
    ∃ (A : Subalgebra ℂ E) (_ : Algebra.FiniteType ℂ A) (d : Polynomial A), d ≠ 0 ∧
      ∃ q : Spec (CommRingCat.of (Localization.Away d)) ⟶ toricKummerCover ℂ (hBranchRatio ℂ),
        IsDominant q ∧ q ≫ z = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away d))) := by
  letI := hBranchToricFunctionField_charZero ℂ
  exact hBranchNormalization_dominantRationalLineFamily ℂ
    (Complex.isPrimitiveRoot_exp 3 (by decide)) hBranchComplexCubeRoot_primitive

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Products with smooth proper complex schemes have the required
dimension and carry the dominant family obtained by taking products
with the rational-line family of the threefold. -/
theorem hBranchComplexKummer_product_smoothProper_dominantRationalLineFamily (m : ℕ)
    {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℂ))
    [IsProper t] [SmoothOfRelativeDimension m t] :
    letI := hBranchToricFunctionField_charZero ℂ
    let z := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
    IsProper (pullback.fst z t ≫ z) ∧ SmoothOfRelativeDimension (3 + m) (pullback.fst z t ≫ z) ∧
    ∃ (A : Subalgebra ℂ E) (_ : Algebra.FiniteType ℂ A) (d : Polynomial A) (_ : d ≠ 0),
      let s := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away d)))
      let a := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial A)))
      ∃ (j : pullback s t ⟶ pullback z t) (i : pullback s t ⟶ pullback a t),
        IsDominant j ∧ IsOpenImmersion i ∧
          j ≫ pullback.snd z t = i ≫ pullback.snd a t := by
  letI := hBranchToricFunctionField_charZero ℂ
  have h := hBranchComplexKummer_product_smoothOfRelativeDimension m t
  letI : Smooth t := SmoothOfRelativeDimension.smooth m t
  letI : Flat t := inferInstance
  exact ⟨h.1, h.2, hBranchNormalization_product_dominantRationalLineFamily ℂ
    (Complex.isPrimitiveRoot_exp 3 (by decide)) hBranchComplexCubeRoot_primitive t⟩

end

end Uniruledness.AbelianCover
