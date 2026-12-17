import Uniruledness.AbelianCover.ExplicitToricKummerFiber
import Uniruledness.AbelianCover.FieldNormalizationDeck
import Uniruledness.AbelianCover.PrimeBranchRatios
import Uniruledness.AppendixA.AffineChartRegularFunctions
import Uniruledness.AppendixA.AffinePicard

/-!
# Galois coordinates and their lifts for the explicit toric cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

set_option backward.isDefEq.respectTransparency false in
theorem hBranchRatio_cubeIndependent (a : CoverCharacter) (b : (toricScheme K).functionField)
    (h : b ^ 3 = ∏ i, hBranchRatio K i ^ (a i).val) : a = 0 := by
  let R := ChartRing K (chartFacets 0)
  let F := (toricScheme K).functionField
  let f := maximalChartInclusion K 0
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K 0
  let _ : UniqueFactorizationMonoid R := maximalChartRing_uniqueFactorization K 0
  let _ : Algebra R F := (affineChartFunctionFieldMap f).hom.toAlgebra
  let _ : IsFractionRing R F := affineChartFunctionFieldMap_isFractionRing f
  let s (i : Fin 4) : R := (hBranchSection K i).onChart 0
  exact primeBranchRatios_cube_independent s (hBranchSection_firstChart_prime K)
    (hBranchSection_firstChart_not_dvd K) a b h

variable [CharZero (toricScheme K).functionField]

/-- Kummer exponents give additive coordinates on the Galois group of the
explicit degree-27 field extension. -/
noncomputable def hBranchKummerGaloisEquiv {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    Additive (Gal(KummerField (hBranchRatio K) / (toricScheme K).functionField)) ≃+
      CoverCharacter := by
  classical
  let F := (toricScheme K).functionField
  let L := KummerField (hBranchRatio K)
  let _ : IsGalois F L := ⟨⟩
  let h := exists_kummerField_radicals (hBranchRatio K) hζ (hBranchRatio_ne_zero K)
  let t := Classical.choose h
  have ht := Classical.choose_spec h
  exact kummerRadicalGaloisEquiv hζ (hBranchRatio_ne_zero K) ht.1
    (IntermediateField.adjoin_eq_top_of_algebra F (Set.range t) ht.2)
    (hBranchRatio_cubeIndependent K)

/-- The Galois coordinates lift to automorphisms of the normalization over
its toric base. -/
noncomputable def hBranchCoverDeckIso {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) (a : CoverCharacter) :
    toricKummerCover K (hBranchRatio K) ≅ toricKummerCover K (hBranchRatio K) :=
  fieldNormalizationDeckIso (toricScheme K) (KummerField (hBranchRatio K))
    ((hBranchKummerGaloisEquiv K hζ).symm a).toMul

theorem hBranchCoverDeckIso_over_base {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) (a : CoverCharacter) :
    (hBranchCoverDeckIso K hζ a).hom ≫ toricKummerCoverMap K (hBranchRatio K) =
      toricKummerCoverMap K (hBranchRatio K) :=
  fieldNormalizationDeckHom_comp (toricScheme K) (KummerField (hBranchRatio K)) _

theorem hBranchCoverDeckIso_add {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) (a b : CoverCharacter) :
    (hBranchCoverDeckIso K hζ (a + b)).hom =
      (hBranchCoverDeckIso K hζ a).hom ≫ (hBranchCoverDeckIso K hζ b).hom := by
  let E := hBranchKummerGaloisEquiv K hζ
  change fieldNormalizationDeckHom _ _ (E.symm (a + b)).toMul = _
  rw [map_add]
  exact fieldNormalizationDeckHom_mul (toricScheme K) (KummerField (hBranchRatio K))
    (E.symm a).toMul (E.symm b).toMul

end Uniruledness.AbelianCover
