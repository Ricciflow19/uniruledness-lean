import Uniruledness.AbelianCover.DiagonalCubicBranchChartMap
import Uniruledness.AbelianCover.FermatSecantSchemeDominance
import Uniruledness.AbelianCover.GenericDiagonalCubicSplitting
import Uniruledness.AbelianCover.NormalizationGenericFiberDominance

/-!
# A dominant secant chart of the actual normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance dominantSecantBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev F := RatFunc K
private abbrev L := KummerField (branchScrollGenericCubicRatios K)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A principal affine parameter chart over the finite extension of the
scroll parameter field maps dominantly to the actual threefold. -/
theorem hBranchNormalization_dominantSecantChart {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    ∃ (A : Type u) (_ : CommRing A)
      (j : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) (L K)))),
      IsOpenImmersion j ∧
      ∃ q : Spec (CommRingCat.of A) ⟶ toricKummerCover K (hBranchRatio K), IsDominant q := by
  letI : Algebra K (L K) := ((algebraMap (F K) (L K)).comp (algebraMap K (F K))).toAlgebra
  letI : IsScalarTower K (F K) (L K) := IsScalarTower.of_algebraMap_eq' rfl
  let ξ' : L K := algebraMap (F K) (L K) (algebraMap K (F K) ξ)
  have hξ' : IsPrimitiveRoot ξ' 3 :=
    (hξ.map_of_injective (algebraMap K (F K)).injective).map_of_injective (algebraMap (F K) (L K)).injective
  let a := branchScrollForward (branchScrollParameterOver K (L K))
  let c := branchScrollDiagonalCoefficients a
  have hC (i : Fin 4) : algebraMap (F K) (L K) (branchScrollGenericDiagonalCoefficients K i) = c i :=
    branchScrollGenericDiagonalCoefficients_map_over K (L K) i
  have hc : c 3 ≠ 0 := by
    rw [← hC]
    exact (map_ne_zero_iff _ (algebraMap (F K) (L K)).injective).mpr
      (branchScrollGenericDiagonalCoefficients_ne_zero K 3)
  have hD : branchScrollMinor a 0 1 2 ≠ 0 := hc
  obtain ⟨r, hr, _, hCube⟩ := branchScrollGenericCubicCoefficientRoots K hξ
  have hRoots (i : Fin 3) : r i.castSucc ^ 3 * c 3 = c i.castSucc := by
    rw [← hC, ← hC]
    exact hCube i.castSucc
  let e := diagonalCubicAffineChartEquiv c hc (fun i : Fin 3 => r i.castSucc)
    (fun i => hr i.castSucc) hRoots
  let f := (fermatSecantAffineChartHom hξ').toRingHom.comp e.symm.toRingHom
  have hf : Function.Injective f := (fermatSecantAffineChartHom_injective (L K) hξ').comp e.symm.injective
  let x := diagonalCubicRecoveredX a hD
  let A := Localization.Away (f x)
  let f' := Localization.awayMap f x
  have hf' : Function.Injective f' := Localization.awayMap_injective_iff.mpr (fun z hz =>
    ⟨0, by simpa only [pow_zero, one_mul] using hf (hz.trans (map_zero f).symm)⟩)
  let ι := Spec.map (CommRingCat.ofHom (algebraMap (FermatSecantParameterOpen ξ') A))
  letI : IsOpenImmersion ι := IsOpenImmersion.of_isLocalization (f x)
  let m := Spec.map (CommRingCat.ofHom f')
  letI : IsDominant m := by
    constructor
    change DenseRange (PrimeSpectrum.comap f')
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hf']
    exact bot_le
  let E := diagonalCubicBranchChartRingEquiv a hD
  let e' := (Scheme.Spec.mapIso E.toCommRingCatIso.op).hom
  obtain ⟨q, hq⟩ := hBranchNormalization_genericFiberChart_isDominant K (L K) hω
  letI : IsDominant q := hq
  exact ⟨A, inferInstance, ι ≫ fermatSecantParameterInclusion ξ', inferInstance, m ≫ e' ≫ q, inferInstance⟩

end

end Uniruledness.AbelianCover
