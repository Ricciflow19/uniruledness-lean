import Uniruledness.AbelianCover.GlobalSectionFrameCoefficients
import Uniruledness.AbelianCover.SchemeLineFramePullback

/-!
# Pullback of regular global section coefficients
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules)

/-- The pullback of a global section, viewed over the top open. -/
def schemeGlobalSectionPullback (s : Γ(M,⊤)) :
    Γ((Scheme.Modules.pullback p).obj M,⊤) :=
  schemeModuleSectionChangeOpen (show p ⁻¹ᵁ (⊤ : X.Opens) = ⊤ by simp)
    (schemeModuleSectionPullback p M s)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeGlobalSectionPullback_restrict (s : Γ(M,⊤)) (U : X.Opens) :
    moduleSectionRestriction ((Scheme.Modules.pullback p).obj M) (le_top : p ⁻¹ᵁ U ≤ ⊤)
      (schemeGlobalSectionPullback p M s) =
      schemeModuleSectionPullback p M (moduleSectionRestriction M (le_top : U ≤ ⊤) s) := by
  have hp := schemeModuleSectionPullback_restrict p M (le_top : U ≤ ⊤) s
  change schemeModuleSectionPullback p M (moduleSectionRestriction M (le_top : U ≤ ⊤) s) = _ at hp
  rw [hp]
  let N := (Scheme.Modules.pullback p).obj M
  let h : p ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := by simp
  let t := schemeModuleSectionPullback p M s
  change N.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ U ≤ ⊤)).op
    (N.presheaf.map (eqToHom (congrArg op h)) t) =
      N.presheaf.map (homOfLE (p.preimage_mono (le_top : U ≤ ⊤))).op t
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  exact congrArg (fun q => N.presheaf.map q t) (Subsingleton.elim _ _)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the pulled-back frame, the coefficient of a pulled-back global
section is the pullback of its original regular coefficient. -/
theorem lineFrameGlobalCoefficient_pullback (U : X.Opens) (e : M.restrict U.ι ≅ structureModule U.toScheme)
    (s : Γ(M,⊤)) :
    lineFrameGlobalCoefficient (schemeLineFramePullback p M U e) (schemeGlobalSectionPullback p M s) =
      p.app U (lineFrameGlobalCoefficient (schemeLineFrameOfTrivialization M U e) s) := by
  let E := schemeLineFrameOfTrivialization M U e
  let F := schemeLineFramePullback p M U e
  apply lineFrameGlobalCoefficient_eq
  have h := congrArg (schemeModuleSectionPullback p M) (lineFrameGlobalCoefficient_spec E s)
  rw [schemeModuleSectionPullback_smul] at h
  have hf := schemeLineFramePullback_sectionValue p M U e
  change schemeModuleSectionPullback p M E.sectionValue = F.sectionValue at hf
  rw [hf] at h
  exact h.trans (schemeGlobalSectionPullback_restrict p M s U).symm

end

end Uniruledness.AbelianCover
