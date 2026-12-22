import Uniruledness.AbelianCover.ComplexCoverProductDimension
import Uniruledness.AbelianCover.DominantRationalMapProduct
import Uniruledness.AbelianCover.FermatCurvePowers
import Uniruledness.AbelianCover.NormalizationProjectiveEmbedding

/-!
# Explicit smooth projective examples in dimensions at least three
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

local instance exampleBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance exampleBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev z := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ

private theorem exists_fermatFactor (m : ℕ) :
    ∃ (T : Scheme.{0}) (t : T ⟶ S), IsProper t ∧ SmoothOfRelativeDimension m t ∧
      (∃ a : S ⟶ T, a ≫ t = 𝟙 S) ∧
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (i : T ⟶ polynomialProjectiveSpace I ℂ),
        IsClosedImmersion i ∧ i ≫ polynomialProjectiveStructureMap I ℂ = t := by
  cases m with
  | zero =>
    let w (_ : Fin 1) : ℂ := 1
    have hw : w 0 ≠ 0 := one_ne_zero
    let i := polynomialProjectivePoint ℂ w (i := 0) hw
    have hi : i ≫ polynomialProjectiveStructureMap (Fin 1) ℂ = 𝟙 S := by
      rw [polynomialProjectivePoint_comp_structureMap ℂ w (i := 0) hw]
      change Spec.map (𝟙 (CommRingCat.of ℂ)) = 𝟙 S
      simp
    have hClosed : IsClosedImmersion i :=
      isClosedImmersion_of_comp_eq_id (polynomialProjectiveStructureMap (Fin 1) ℂ) i hi
    exact ⟨S, 𝟙 S, inferInstance, inferInstance, ⟨𝟙 S, Category.id_comp _⟩,
      Fin 1, inferInstance, inferInstance, i, hClosed, hi⟩
  | succ m =>
    obtain ⟨hP, hS⟩ := fermatPowerMap_smoothProper ℂ m
    exact ⟨fermatPower ℂ m, fermatPowerMap ℂ m, hP, hS, fermatPower_hasPoint ℂ m,
      fermatPower_has_projectiveEmbedding ℂ m⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
/-- In each dimension `3 + m` the explicit normalization times a
pointed Fermat power is a nonempty smooth projective scheme. The
same product admits a dominant rational projective-line family
over the chosen factor and a two-dimensional parameter algebra. -/
theorem exists_complex_projective_dominantLine_example (m : ℕ) :
    ∃ (T : Scheme.{0}) (t : T ⟶ S),
      let X := pullback z t
      let b := pullback.fst z t ≫ z
      Nonempty X ∧ IsProper b ∧ SmoothOfRelativeDimension (3 + m) b ∧
      (∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (i : X ⟶ polynomialProjectiveSpace I ℂ),
        IsClosedImmersion i ∧ i ≫ polynomialProjectiveStructureMap I ℂ = b) ∧
      ∃ (A : Subalgebra ℂ (RatFunc (KummerField (branchScrollGenericCubicRatios ℂ))))
        (_ : Algebra.FiniteType ℂ A), Algebra.trdeg ℂ A = 2 ∧
        let a := polynomialProjectiveStructureMap (ULift (Fin 2)) A ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
        ∃ r : pullback a t ⤏ X, r.IsDominant ∧ r.IsOver (pullback.snd a t) (pullback.snd z t) := by
  obtain ⟨T, t, hP, hS, ⟨u, hu⟩, I, hI, hNonempty, i, hIClosed, hi⟩ := exists_fermatFactor m
  letI : IsProper t := hP
  letI : SmoothOfRelativeDimension m t := hS
  letI : Smooth t := SmoothOfRelativeDimension.smooth m t
  letI : Flat t := inferInstance
  letI : Fintype I := hI
  letI : Nonempty I := hNonempty
  let X := pullback z t
  let b := pullback.fst z t ≫ z
  have hNonemptyX : Nonempty X := by
    have hl : (𝟙 Z) ≫ z = (z ≫ u) ≫ t := by
      rw [Category.assoc, hu, Category.comp_id, Category.id_comp]
    let l : Z ⟶ X := pullback.lift (𝟙 Z) (z ≫ u) hl
    letI : IsIntegral Z := toricKummerCover_isIntegral ℂ (hBranchRatio ℂ)
    obtain ⟨p⟩ : Nonempty Z := inferInstance
    exact ⟨l p⟩
  obtain ⟨j, hJ, hj⟩ := hBranchNormalization_has_projectiveEmbedding ℂ hBranchComplexCubeRoot_primitive
  obtain ⟨e, hE, he⟩ := exists_projectiveProductEmbedding ℂ z t j i hJ hIClosed hj hi
  have hSmooth := hBranchComplexKummer_product_smoothOfRelativeDimension m t
  have hRational := hBranchNormalization_product_dominantProjectiveLineRationalMap ℂ
    (Complex.isPrimitiveRoot_exp 3 (by decide)) hBranchComplexCubeRoot_primitive t
  refine ⟨T, t, hNonemptyX, hSmooth.1, hSmooth.2, ?_, hRational⟩
  exact ⟨(ToricHomogeneousIndex × Fin 4) × I, inferInstance, inferInstance, e, hE, he⟩

end

end Uniruledness.AbelianCover
