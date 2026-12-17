import Uniruledness.AbelianCover.NormalizationAffineOpenSections
import Uniruledness.AbelianCover.NormalizationSectionRestriction

/-!
# Comparison of generic and ordinary evaluations of regular sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA

noncomputable section

local instance genericSectionBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance genericSectionBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev X := toricScheme ℂ
private abbrev L := KummerField (hBranchRatio ℂ)
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular section can be evaluated in any affine chart by finding
its representative in the common generic field. -/
theorem normalizationAffineOpenEvaluation_of_genericValue {A : CommRingCat}
    (j : Spec A ⟶ Z) (α : A →+* L) (hα : Function.Injective α)
    (hGeneric : Spec.map (CommRingCat.ofHom α) ≫ j = extensionToNormalization X L)
    (U : X.Opens) [Nonempty U] (hBase : IsAffineOpen U)
    (hSub : range j ⊆ n ⁻¹ᵁ U)
    (q : normalizationComplexPoints) (hq : normalizationComplexPointSupport q ∈ n ⁻¹ᵁ U)
    (ev : A →+* ℂ)
    (he : Spec.map (CommRingCat.ofHom ev) ≫ j = (normalizationComplexPointEquiv.symm q).val)
    (x : Γ(Z, n ⁻¹ᵁ U)) (a : A) (ha : α a = normalizationSectionsToField X L U x) :
    normalizationAffineOpenEvaluation (hBase.preimage n) q hq x = ev a := by
  let hU := hBase.preimage n
  have hRange : range j ⊆ range hU.fromSpec := by rwa [hU.range_fromSpec]
  let l := IsOpenImmersion.lift hU.fromSpec j hRange
  have hl : l ≫ hU.fromSpec = j := IsOpenImmersion.lift_fac _ _ _
  let F := Spec.preimage l
  have hF : Spec.map F = l := Spec.map_preimage l
  let g := CommRingCat.ofHom α
  let ε := CommRingCat.ofHom ev
  let t := CommRingCat.ofHom (normalizationAffineOpenEvaluation hU q hq)
  have hField : F ≫ g = normalizationSectionsToField X L U := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, hF, hl, hGeneric, extensionToNormalization_eq_specMap X L U hBase]
  have hEv : F ≫ ε = t := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, hF, hl, he, normalizationAffineOpenEvaluation_spec]
  have ha' : F x = a := hα ((ConcreteCategory.congr_hom hField x).trans ha.symm)
  exact (ConcreteCategory.congr_hom hEv x).symm.trans (congrArg ev ha')

end

end Uniruledness.AbelianCover
