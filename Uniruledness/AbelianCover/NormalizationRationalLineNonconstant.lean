import Uniruledness.AbelianCover.BranchAlgebraGround
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts
import Uniruledness.AbelianCover.GenericDiagonalCubicSplitting
import Uniruledness.AbelianCover.RationalLineNonconstant

/-!
# Generic nonconstancy of the rational-line map to the normalized threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

noncomputable section

universe u

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

variable (K : Type u) [Field K] [CharZero K]

local instance nonconstantLineBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev B := BranchAlgebra (hBranchChartSections K 0)
private abbrev L := KummerField (branchScrollGenericCubicRatios K)
private abbrev E := RatFunc (L K)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- An injective coordinate map from the actual character chart to the
rational functions of the line cannot be constant along that line. -/
theorem hBranchNormalization_rationalLine_no_constant_genericMap
    (g : B K →ₐ[K] RatFunc (E K)) (hg : Function.Injective g) :
    ¬ ∃ f : B K →ₐ[K] E K,
      (IsScalarTower.toAlgHom K (E K) (RatFunc (E K))).comp f = g := by
  rintro ⟨f, he⟩
  let R := ChartRing K (chartFacets 0)
  let b := IsScalarTower.toAlgHom K R (B K)
  have hb : Function.Injective b := by
    intro r s h
    change Finsupp.single (0 : CoverCharacter) r = Finsupp.single 0 s at h
    simpa only [Finsupp.single_eq_same] using congrArg (fun t : CoverCharacter →₀ R => t 0) h
  have hf : Function.Injective f := by
    intro r s h
    apply hg
    rw [← he]
    exact congrArg (IsScalarTower.toAlgHom K (E K) (RatFunc (E K))) h
  let e := (maximalChartRingEquiv K 0).symm
  exact not_injective_affineThree_to_rationalLineBase K (L K)
    (f.comp (b.comp e.toAlgHom)) (hf.comp (hb.comp e.injective))

end

end Uniruledness.AbelianCover
