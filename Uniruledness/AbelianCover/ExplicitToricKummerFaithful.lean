import Uniruledness.AbelianCover.ExplicitToricKummerAction
import Uniruledness.AbelianCover.FieldNormalizationDeckFaithful

/-!
# Faithful deck action on the explicit degree-27 normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option backward.isDefEq.respectTransparency false in
/-- All 27 character labels give distinct deck transformations of the
explicit normalization. -/
theorem hBranchCoverDeckHom_injective {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    Function.Injective (fun a : CoverCharacter => (hBranchCoverDeckIso K hζ a).hom) := by
  let X := toricScheme K
  let L := KummerField (hBranchRatio K)
  let R := ChartRing K (chartFacets 0)
  let _ : IsDomain R := chartRing_isDomain K (chartFacets 0)
  let j : Spec (CommRingCat.of R) ⟶ X := maximalChartInclusion K 0
  let _ : IsOpenImmersion j := maximalChartInclusion_isOpenImmersion K 0
  let U := j.opensRange
  let _ : Nonempty U := by
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of R)) := inferInstance
    exact ⟨⟨j x, ⟨x, rfl⟩⟩⟩
  intro a b h
  apply (hBranchKummerGaloisEquiv K hζ).symm.injective
  exact fieldNormalizationDeckHom_injective X L U (isAffineOpen_opensRange j) h

end Uniruledness.AbelianCover
