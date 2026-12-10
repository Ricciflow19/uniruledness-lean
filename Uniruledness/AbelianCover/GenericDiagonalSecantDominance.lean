import Uniruledness.AbelianCover.DiagonalFermatAffineChart
import Uniruledness.AbelianCover.FermatSecantDominance
import Uniruledness.AbelianCover.GenericDiagonalCubicSplitting
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Dominant secants on the split generic diagonal surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

private abbrev F := RatFunc K
private abbrev L := KummerField (branchScrollGenericCubicRatios K)

private def splitCoefficient (i : Fin 4) : L K :=
  algebraMap (F K) (L K) (branchScrollGenericDiagonalCoefficients K i)

private def splitRoot (ξ : K) : L K :=
  algebraMap (F K) (L K) (algebraMap K (F K) ξ)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine generic diagonal surface, after the explicit finite
extension, admits a dominant map from an open of the affine parameter plane. -/
theorem branchScrollGenericDiagonal_secantDominant {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    ∃ φ : Spec (CommRingCat.of (FermatSecantParameterOpen (splitRoot K ξ))) ⟶
      Spec (CommRingCat.of (DiagonalCubicAffineChart (splitCoefficient K))), IsDominant φ := by
  let ξ' := splitRoot K ξ
  have hξ' : IsPrimitiveRoot ξ' 3 :=
    (hξ.map_of_injective (algebraMap K (F K)).injective).map_of_injective (algebraMap (F K) (L K)).injective
  let c := splitCoefficient K
  have hc : c 3 ≠ 0 :=
    (map_ne_zero_iff (algebraMap (F K) (L K)) (algebraMap (F K) (L K)).injective).mpr
      (branchScrollGenericDiagonalCoefficients_ne_zero K 3)
  obtain ⟨r, hr, _, hCube⟩ := branchScrollGenericCubicCoefficientRoots K hξ
  let e := diagonalCubicAffineChartEquiv c hc (fun i : Fin 3 => r i.castSucc)
    (fun i => hr i.castSucc) (fun i => hCube i.castSucc)
  let f := (fermatSecantAffineChartHom hξ').comp e.symm.toAlgHom
  have hf : Function.Injective f := (fermatSecantAffineChartHom_injective hξ').comp e.symm.injective
  refine ⟨Spec.map (CommRingCat.ofHom f.toRingHom), ⟨?_⟩⟩
  change DenseRange (PrimeSpectrum.comap f.toRingHom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hf]
  exact bot_le

end

end Uniruledness.AbelianCover
