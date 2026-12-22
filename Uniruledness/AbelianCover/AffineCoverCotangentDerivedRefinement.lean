import Uniruledness.AbelianCover.AffineCoverCotangentCechDerivedHOne
import Uniruledness.AbelianCover.CotangentCechComparisonNaturality

/-!
# Ordinary differential representatives under affine cover refinement
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite

universe u

noncomputable section

local instance affineCotangentRefinementHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived class of an ordinary cotangent Čech class is unchanged
by restricting the representative to a finer finite affine cover. -/
theorem affineCoverCotangentCechDerivedHOneEquiv_refinement
    (U : I → X.Opens) (V : J → X.Opens) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))
    (hAU : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (hAV : ∀ T : Finset J, T.Nonempty → IsAffineOpen (T.inf V))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    (c : ModulePresheafCechHOne (schemeCotangentPresheaf K f) U) :
    letI := schemeModuleGroundLinear K f
    affineCoverCotangentCechDerivedHOneEquiv K f V hAV hV
      (modulePresheafCechRefinementHOne (schemeCotangentPresheaf K f) U V ρ hρ c) =
      affineCoverCotangentCechDerivedHOneEquiv K f U hAU hU c := by
  letI := schemeModuleGroundLinear K f
  let M := schemeRelativeCotangentSheaf K f
  let η := schemeRelativeCotangentToSheafSections K f
  have hAffU (i : I) : IsAffineOpen (U i) := by simpa only [Finset.inf_singleton] using hAU {i} ⟨i, by simp⟩
  have hAffV (j : J) : IsAffineOpen (V j) := by simpa only [Finset.inf_singleton] using hAV {j} ⟨j, by simp⟩
  let W : ULift.{u} I → X.Opens := fun i => U i.down
  have hW : iSup W = ⊤ := by
    rw [← hU]
    apply le_antisymm
    · exact iSup_le (fun i => le_iSup U i.down)
    · exact iSup_le (fun i => le_iSup W (ULift.up i))
  letI : M.IsQuasicoherent :=
    schemeRelativeCotangentSheaf_isQuasicoherent_of_cover K f W (fun i => hAffU i.down) hW
  let hBU (T : Finset I) (hT : T.Nonempty) :=
    schemeRelativeCotangentToSheafSections_affine_bijective K f (hAU T hT)
  let hBV (T : Finset J) (hT : T.Nonempty) :=
    schemeRelativeCotangentToSheafSections_affine_bijective K f (hAV T hT)
  let S := modulePresheafCechHOneEquivOfSectionwiseBijective η U hBU
  let T := modulePresheafCechHOneEquivOfSectionwiseBijective η V hBV
  change affineCoverCechDerivedHOneEquiv K f M V hAffV hV
    (T (modulePresheafCechRefinementHOne (schemeCotangentPresheaf K f) U V ρ hρ c)) =
      affineCoverCechDerivedHOneEquiv K f M U hAffU hU (S c)
  rw [show T (modulePresheafCechRefinementHOne (schemeCotangentPresheaf K f) U V ρ hρ c) =
      modulePresheafCechRefinementHOne (schemeModuleGroundPresheaf K f M) U V ρ hρ (S c) from
    modulePresheafCechHOneEquivOfSectionwiseBijective_refinement η U V ρ hρ hBU hBV c]
  exact affineCoverCechDerivedHOneEquiv_refinement K f M U V ρ hρ hAffU hAffV hU hV (S c)

end

end Uniruledness.AbelianCover
