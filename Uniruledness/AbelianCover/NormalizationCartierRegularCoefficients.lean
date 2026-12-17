import Uniruledness.AbelianCover.NormalizationSectionRestriction
import Uniruledness.AbelianCover.ToricCartierSectionNorm
import Uniruledness.AbelianCover.ToricFaceSectionCoordinates

/-!
# Regular coefficients over the affine toric face charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance cartierRegularBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance cartierRegularFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s
local instance cartierRegularFaceNonempty (s : FanFace) : Nonempty (faceScheme K s.val) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  infer_instance
local instance toricNormFaceNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable (L : Type u) [Field L] [Algebra (F K) L]

private abbrev B (s : FanFace) := Γ(fieldNormalization (X K) L,
  fieldNormalizationMap (X K) L ⁻¹ᵁ toricFaceOpen K s)

private theorem toricFaceOpen_affine (s : FanFace) : IsAffineOpen (toricFaceOpen K s) := by
  letI : IsAffine (faceScheme K s.val) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartRing K s.val))))
  change IsAffineOpen (toricFaceInclusion K s ''ᵁ ⊤)
  rw [(toricFaceInclusion K s).image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

/-- Rational evaluation of a section on the normalization above a toric face. -/
def normalizationToricFaceValue (s : FanFace) : B K L s ⟶ CommRingCat.of L :=
  letI := toricNormFaceNonempty K s
  normalizationSectionsToField (X K) L (toricFaceOpen K s)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational evaluation of a regular normalization section over
an affine face is integral over its toric chart coordinate ring. -/
theorem normalizationSectionsToField_toricFace_isIntegral (s : FanFace) (a : B K L s) :
    letI := ((algebraMap (F K) L).comp (branchLogFaceFieldMap K s)).toAlgebra
    IsIntegral (ChartRing K s.val) (normalizationToricFaceValue K L s a) := by
  let U := toricFaceOpen K s
  let E := (affineChartCoordinates (toricFaceInclusion K s)).commRingCatIsoToRingEquiv
  letI : Algebra Γ(X K, U) L := ((algebraMap (F K) L).comp ((X K).germToFunctionField U).hom).toAlgebra
  letI : Algebra (ChartRing K s.val) L := ((algebraMap (F K) L).comp (branchLogFaceFieldMap K s)).toAlgebra
  have h : (algebraMap Γ(X K, U) L).comp E.toRingHom = algebraMap (ChartRing K s.val) L :=
    RingHom.ext fun _ => rfl
  exact (E.isIntegral_iff h _).mpr
    (normalizationSectionsToField_isIntegral (X K) L U (toricFaceOpen_affine K s) a)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8600000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a positive multiple of the canonical correction, regular
affine normalization coefficients of one common rational section
all vanish. -/
theorem normalizationCanonicalPowers_chartCoefficients_eq_zero [CharZero (F K)] [FiniteDimensional (F K) L]
    (n : ℕ) (hn : 0 < n) (z : L) (a : ∀ i : MaximalChart, B K L (maximalFace i))
    (ha : ∀ i : MaximalChart, normalizationToricFaceValue K L (maximalFace i) (a i) =
      z / algebraMap (F K) L (toricFunctionFieldCartierFrame K (n • canonicalCubeBaseDivisor) i : F K)) :
    a = 0 := by
  have hz : z = 0 := toricCanonicalPowers_regularRationalCoefficient_eq_zero K L n hn z (by
    intro i
    letI : Algebra (ChartRing K (chartFacets i)) L :=
      ((algebraMap (F K) L).comp (branchLogFaceFieldMap K (maximalFace i))).toAlgebra
    change _root_.IsIntegral (ChartRing K (chartFacets i))
      (z / algebraMap (F K) L (toricFunctionFieldCartierFrame K (n • canonicalCubeBaseDivisor) i : F K))
    rw [← ha i]
    exact normalizationSectionsToField_toricFace_isIntegral K L (maximalFace i) (a i))
  funext i
  letI := toricNormFaceNonempty K (maximalFace i)
  have hAffine := toricFaceOpen_affine K (maximalFace i)
  have hInj : Function.Injective (normalizationToricFaceValue K L (maximalFace i)) :=
    normalizationSectionsToField_injective (X K) L (toricFaceOpen K (maximalFace i)) hAffine
  apply hInj
  change normalizationToricFaceValue K L (maximalFace i) (a i) = (normalizationToricFaceValue K L (maximalFace i)).hom 0
  rw [ha i, hz, zero_div, map_zero]

end

end Uniruledness.AbelianCover
