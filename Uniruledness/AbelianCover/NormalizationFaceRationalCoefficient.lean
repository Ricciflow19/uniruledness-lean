import Uniruledness.AbelianCover.ExplicitBranchLogCotangentLocalization
import Uniruledness.AbelianCover.NormalizationCotangentPullbackGeneric

/-!
# Actual pullback of a toric coefficient on a smaller open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationFaceCoefficientIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance normalizationFaceCoefficientImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

private abbrev X := toricScheme K
private abbrev U (s : FanFace) := toricFaceInclusion K s ''ᵁ ⊤

variable (L : Type u) [Field L] [Algebra (X K).functionField L]

private abbrev p := fieldNormalizationMap (X K) L

/-- Restrict an actual affine face coefficient and pull it back to
the normalization preimage of the smaller open. -/
def normalizationFaceCoefficient (s : FanFace) (W : (X K).Opens) (h : W ≤ U K s)
    (a : ChartRing K s.val) : Γ(fieldNormalization (X K) L, p K L ⁻¹ᵁ W) := by
  let e := @affineChartCoordinates (X K) (normalizationFaceCoefficientIntegral K)
    (CommRingCat.of (ChartRing K s.val)) (toricFaceInclusion K s) (toricFaceInclusion_isOpenImmersion K s)
  exact (p K L).app W ((X K).presheaf.map (homOfLE h).op (e.hom a))

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational value of that regular pullback coefficient is its
original toric rational value included in the normalization field. -/
theorem normalizationFaceCoefficient_toField (s : FanFace) (W : (X K).Opens) [Nonempty W]
    (h : W ≤ U K s) (a : ChartRing K s.val) :
    normalizationSectionsToField (X K) L W (normalizationFaceCoefficient K L s W h a) =
      algebraMap (X K).functionField L (branchLogFaceFieldMap K s a) := by
  let X₀ := X K
  let E := affineChartCoordinates (toricFaceInclusion K s)
  let U₀ := U K s
  letI : Nonempty U₀ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty W)
    exact ⟨⟨x.val, h x.property⟩⟩
  let r := X₀.presheaf.map (homOfLE h).op
  have hR : r ≫ X₀.germToFunctionField W = X₀.germToFunctionField U₀ := X₀.presheaf.germ_res _ _ _
  have hValue : X₀.germToFunctionField W (r (E.hom a)) = branchLogFaceFieldMap K s a :=
    ConcreteCategory.congr_hom hR (E.hom a)
  have he := ConcreteCategory.congr_hom (normalizationSectionPullback_toField X₀ L W) (r (E.hom a))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Scheme.Hom.appLE_eq_app, hValue] at he
  exact he

end

end Uniruledness.AbelianCover
