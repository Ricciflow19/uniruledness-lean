import Uniruledness.AbelianCover.NormalizationFermatProductTopology
import Uniruledness.AbelianCover.ExplicitProjectiveExamples
import Uniruledness.AbelianCover.FermatComplexPathConnected
import Uniruledness.AbelianCover.NormalizationComplexPathConnected
import Uniruledness.AbelianCover.ProjectiveComplexPointsConnectedScheme

/-!
# The concrete projective examples of every complex dimension at least three
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA Topology Set
open scoped LinearAlgebra.Projectivization

noncomputable section

local instance exampleFamilyBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance exampleFamilyBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Ground := Spec (CommRingCat.of ℂ)
private abbrev BaseScheme := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev baseMap := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev Z := normalizationComplexPoints
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev ParameterField := RatFunc (KummerField (branchScrollGenericCubicRatios ℂ))
private abbrev Line := ULift (Fin 2)

/-- The article's projective example with m additional elliptic curve
factors. Its zero-power case is the actual normalization itself. -/
def normalizationFermatExample : ℕ → Scheme.{0}
  | 0 => BaseScheme
  | m+1 => pullback baseMap (fermatPowerMap ℂ m)

/-- The structural morphism of the concrete example to the complex field. -/
def normalizationFermatExampleMap : ∀ m, normalizationFermatExample m ⟶ Ground
  | 0 => baseMap
  | m+1 => pullback.fst baseMap (fermatPowerMap ℂ m) ≫ baseMap

/-- Each concrete example has the specified complex dimension and is
smooth and proper. -/
theorem normalizationFermatExample_smoothProper (m : ℕ) :
    IsProper (normalizationFermatExampleMap m) ∧
      SmoothOfRelativeDimension (3 + m) (normalizationFermatExampleMap m) := by
  cases m with
  | zero =>
    exact ⟨toricKummerCover_proper ℂ (hBranchRatio ℂ),hBranchComplexKummer_smoothOfRelativeDimension⟩
  | succ m =>
    obtain ⟨hP,hS⟩ := fermatPowerMap_smoothProper ℂ m
    letI : IsProper (fermatPowerMap ℂ m) := hP
    letI : SmoothOfRelativeDimension (m+1) (fermatPowerMap ℂ m) := hS
    exact hBranchComplexKummer_product_smoothOfRelativeDimension (m+1) (fermatPowerMap ℂ m)

/-- The zero-power product topology identifies with the original
native normalization. -/
private def zeroFermatHomeomorph : Z ≃ₜ Z × T 0 where
  toFun z := (z,fun i => Fin.elim0 i)
  invFun := Prod.fst
  left_inv := fun _ => rfl
  right_inv := fun p => Prod.ext rfl (funext fun i => Fin.elim0 i)
  continuous_toFun := continuous_id.prodMk continuous_const
  continuous_invFun := continuous_fst

/-- Every concrete example carries an actual closed projective model
whose complex point space has the exact native product topology.
This topology is path connected. -/
theorem normalizationFermatExample_projectiveConnectedModel (m : ℕ) :
    ∃ (I : Type) (f : Fintype I) (d : DecidableEq I) (_ : Nonempty I),
      letI := f
      letI := d
      ∃ e : normalizationFermatExample m ⟶ polynomialProjectiveSpace I ℂ,
        IsClosedImmersion e ∧
        e ≫ polynomialProjectiveStructureMap I ℂ = normalizationFermatExampleMap m ∧
        Nonempty (projectiveComplexPointImage I e ≃ₜ Z × T m) ∧
        PathConnectedSpace (projectiveComplexPointImage I e) := by
  letI : PathConnectedSpace Z := normalizationComplexPoints_pathConnected
  letI : PathConnectedSpace fermatProjectiveComplexCurve := fermatProjectiveComplexCurve_pathConnectedSpace
  cases m with
  | zero =>
    obtain ⟨e,hE,hMap,⟨H⟩⟩ := normalization_has_analyticProjectiveModel
    exact ⟨ToricHomogeneousIndex × Fin 4,inferInstance,inferInstance,inferInstance,e,hE,hMap,
      ⟨H.trans zeroFermatHomeomorph⟩,H.symm.pathConnectedSpace⟩
  | succ m =>
    obtain ⟨I,f,d,hNE,e,hE,hMap,⟨H⟩⟩ := normalizationFermatProduct_has_analyticProjectiveModel m
    letI := f
    letI := d
    letI := hNE
    exact ⟨I,f,d,hNE,e,hE,hMap,⟨H⟩,H.symm.pathConnectedSpace⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The concrete example is connected as a scheme, as well as in its
ordinary complex point topology. -/
theorem normalizationFermatExample_connectedSpace (m : ℕ) :
    ConnectedSpace (normalizationFermatExample m) := by
  letI : IsProper (normalizationFermatExampleMap m) := (normalizationFermatExample_smoothProper m).1
  letI : LocallyOfFiniteType (normalizationFermatExampleMap m) := inferInstance
  obtain ⟨I,f,d,hNE,e,hE,hMap,_,hPath⟩ := normalizationFermatExample_projectiveConnectedModel m
  letI := f
  letI := d
  letI := hNE
  letI : IsClosedImmersion e := hE
  letI : PathConnectedSpace (projectiveComplexPointImage I e) := hPath
  exact projectiveScheme_connectedSpace_of_complexPoints I (normalizationFermatExampleMap m) e hMap

/-- The scheme of projective lines over the two-dimensional parameter
algebra, with the same spectator Fermat factors as the target. -/
def normalizationFermatExampleLineDomain (m : ℕ) (A : Subalgebra ℂ ParameterField) : Scheme.{0} :=
  match m with
  | 0 => polynomialProjectiveSpace Line A
  | m+1 => pullback
      (polynomialProjectiveStructureMap Line A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
      (fermatPowerMap ℂ m)

/-- The actual example in every dimension is dominated by the explicit
projective-line family over a two-dimensional parameter algebra and
the fixed spectator factor. -/
theorem normalizationFermatExample_dominantLine (m : ℕ) :
    ∃ (A : Subalgebra ℂ ParameterField) (_ : Algebra.FiniteType ℂ A),
      Algebra.trdeg ℂ A = 2 ∧
      ∃ f : normalizationFermatExampleLineDomain m A ⤏ normalizationFermatExample m,
        f.IsDominant := by
  cases m with
  | zero =>
    obtain ⟨A,hA,hDim,f,hF,_⟩ :=
      hBranchNormalization_has_dominantProjectiveLineRationalMap_overSurface ℂ
        (Complex.isPrimitiveRoot_exp 3 (by decide)) hBranchComplexCubeRoot_primitive
    exact ⟨A,hA,hDim,f,hF⟩
  | succ m =>
    obtain ⟨_,hS⟩ := fermatPowerMap_smoothProper ℂ m
    letI : SmoothOfRelativeDimension (m+1) (fermatPowerMap ℂ m) := hS
    letI : Smooth (fermatPowerMap ℂ m) := SmoothOfRelativeDimension.smooth (m+1) (fermatPowerMap ℂ m)
    letI : Flat (fermatPowerMap ℂ m) := inferInstance
    obtain ⟨A,hA,hDim,f,hF,_⟩ :=
      hBranchNormalization_product_dominantProjectiveLineRationalMap ℂ
        (Complex.isPrimitiveRoot_exp 3 (by decide)) hBranchComplexCubeRoot_primitive (fermatPowerMap ℂ m)
    exact ⟨A,hA,hDim,f,hF⟩

end

end Uniruledness.AbelianCover
