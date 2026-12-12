import Uniruledness.AbelianCover.DominantFamilyProduct
import Uniruledness.AbelianCover.NormalizationRationalLineFamily

/-!
# Dominant rational-line families on products with the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance productFamilyBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev L := KummerField (branchScrollGenericCubicRatios K)
private abbrev z := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The product of the actual normalization with a flat ground-field
scheme has a dominant family with domain open in the product of the
original affine-line parameter space and that scheme. -/
theorem hBranchNormalization_product_dominantRationalLineFamily {ξ : K}
    (hξ : IsPrimitiveRoot ξ 3) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) [Flat t] :
    ∃ (A : Subalgebra K (RatFunc (L K))) (_ : Algebra.FiniteType K A)
      (d : Polynomial A) (_ : d ≠ 0),
      let s := Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away d)))
      let a := Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial A)))
      ∃ (j : pullback s t ⟶ pullback (z K) t) (i : pullback s t ⟶ pullback a t),
        IsDominant j ∧ IsOpenImmersion i ∧
        j ≫ pullback.snd (z K) t = i ≫ pullback.snd a t := by
  obtain ⟨A, hA, d, hd, q, hQ, hq⟩ := hBranchNormalization_dominantRationalLineFamily K hξ hζ
  let s := Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away d)))
  let a := Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial A)))
  let i := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial A) (Localization.Away d)))
  letI : IsOpenImmersion i := IsOpenImmersion.of_isLocalization d
  letI : IsDominant q := hQ
  letI : IsProper (z K) := toricKummerCover_proper K (hBranchRatio K)
  letI : QuasiSeparatedSpace (toricKummerCover K (hBranchRatio K)) :=
    quasiSeparatedSpace_of_quasiSeparated (z K)
  letI : CompactSpace (Spec (CommRingCat.of (Localization.Away d))) :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (Localization.Away d)))
  letI : QuasiCompact q := quasiCompact_of_compactSpace q
  have hi : i ≫ a = s := by
    rw [← Spec.map_comp]
    rfl
  have hs : q ≫ z K = s := hq
  obtain ⟨j, k, hJ, hK, _, _, he⟩ := dominantOpenFamily_product q i (z K) a t (hs.trans hi.symm)
  refine ⟨A, hA, d, hd, ?_⟩
  let c := (pullback.congrHom hs (rfl : t = t)).inv
  letI : IsDominant j := hJ
  letI : IsOpenImmersion k := hK
  refine ⟨c ≫ j, c ≫ k, inferInstance, inferInstance, ?_⟩
  change (c ≫ j) ≫ pullback.snd (z K) t = (c ≫ k) ≫ pullback.snd a t
  simpa only [Category.assoc] using congrArg (fun h => c ≫ h) he

end

end Uniruledness.AbelianCover
