import Uniruledness.AbelianCover.AffineCoverCotangentDerivedRefinement
import Uniruledness.AbelianCover.SchemeLineDerivedChernClass
import Uniruledness.AbelianCover.SchemeLineFrameChernRefinement
import Uniruledness.AbelianCover.SeparatedAffineCoverIntersections

/-!
# The first derived cotangent Chern class is independent of affine frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

noncomputable section

local instance derivedChernIndependenceHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

set_option maxHeartbeats 5600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first derived Chern class computed from frames restricts
to the same derived class on a finer affine cover. -/
theorem schemeLineFrameDerivedChernClass_refinement (M : X.Modules)
    (U : I → X.Opens) (V : J → X.Opens) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))
    (hAU : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (hAV : ∀ T : Finset J, T.Nonempty → IsAffineOpen (T.inf V))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) (E : ∀ i, SchemeLineFrame M (U i)) :
    schemeLineFrameDerivedChernClass K f M U hAU hU E =
      schemeLineFrameDerivedChernClass K f M V hAV hV (fun j => (E (ρ j)).restrict M (hρ j)) := by
  letI := schemeModuleGroundLinear K f
  let c := schemeLineFrameChernClass M K f U E
  let C := affineCoverCotangentCechDerivedHOneEquiv K f V hAV hV
  calc
    _ = C (modulePresheafCechRefinementHOne (schemeCotangentPresheaf K f) U V ρ hρ c) :=
      (affineCoverCotangentCechDerivedHOneEquiv_refinement K f U V ρ hρ hAU hAV hU hV c).symm
    _ = _ := congrArg C (schemeLineFrameChernClass_refinement K f U V ρ hρ M E)

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a separated scheme, finite affine covers and geometric frames
compute the same first derived Chern class for a given line module. -/
theorem schemeLineFrameDerivedChernClass_eq_of_covers [IsSeparated f] (M : X.Modules)
    (U : I → X.Opens) (V : J → X.Opens)
    (hAU : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (hAV : ∀ T : Finset J, T.Nonempty → IsAffineOpen (T.inf V))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    (E : ∀ i, SchemeLineFrame M (U i)) (F : ∀ j, SchemeLineFrame M (V j)) :
    schemeLineFrameDerivedChernClass K f M U hAU hU E =
      schemeLineFrameDerivedChernClass K f M V hAV hV F := by
  letI := schemeModuleGroundLinear K f
  let W (i : I × J) := U i.1 ⊓ V i.2
  have hW : iSup W = ⊤ := by
    apply top_unique
    intro x _
    have hxU : x ∈ iSup U := by rw [hU]; trivial
    have hxV : x ∈ iSup V := by rw [hV]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hxV
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩
  have hPair (i : I × J) : IsAffineOpen (W i) := by
    have hi : IsAffineOpen (U i.1) := by simpa only [Finset.inf_singleton] using hAU {i.1} ⟨i.1, by simp⟩
    have hj : IsAffineOpen (V i.2) := by simpa only [Finset.inf_singleton] using hAV {i.2} ⟨i.2, by simp⟩
    exact (isAffineHom_diagonal_iff (f := f)).mp inferInstance
      ⊤ (isAffineOpen_top _) (U i.1) (by simp) (V i.2) (by simp) hi hj
  let hAW := isAffineOpen_finsetInf_of_separated f W hPair
  let E' (i : I × J) := (E i.1).restrict M (inf_le_left : W i ≤ U i.1)
  let F' (i : I × J) := (F i.2).restrict M (inf_le_right : W i ≤ V i.2)
  have eU := schemeLineFrameDerivedChernClass_refinement K f M U W Prod.fst (fun _ => inf_le_left)
    hAU hAW hU hW E
  have eV := schemeLineFrameDerivedChernClass_refinement K f M V W Prod.snd (fun _ => inf_le_right)
    hAV hAW hV hW F
  have eW : schemeLineFrameDerivedChernClass K f M W hAW hW E' =
      schemeLineFrameDerivedChernClass K f M W hAW hW F' :=
    congrArg (affineCoverCotangentCechDerivedHOneEquiv K f W hAW hW)
      (schemeLineFrameChernClass_frameChange M K f W E' F').symm
  exact eU.trans (eW.trans eV.symm)

end

end Uniruledness.AbelianCover
