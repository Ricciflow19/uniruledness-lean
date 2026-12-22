import Uniruledness.AbelianCover.AffineCoverCotangentDerivedPullbackRefinement
import Uniruledness.AbelianCover.SeparatedAffineCoverIntersections

/-!
# Independence of the affine cover for derived cotangent pullback
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

universe u

noncomputable section

local instance cotangentDerivedPullbackIndependenceHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable (p : Y ⟶ X) [IsAffineHom p]
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

set_option maxHeartbeats 7800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two finite affine covers of a separated base compute the same
pullback map on first algebraic cotangent cohomology. -/
theorem affineCoverCotangentDerivedHOnePullback_eq_of_covers [IsSeparated f]
    (U : I → X.Opens) (V : J → X.Opens)
    (hAU : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (hAV : ∀ T : Finset J, T.Nonempty → IsAffineOpen (T.inf V))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) :
    letI := schemeModuleGroundLinear K f
    letI := schemeModuleGroundLinear K (p ≫ f)
    affineCoverCotangentDerivedHOnePullback K f p U hAU hU =
      affineCoverCotangentDerivedHOnePullback K f p V hAV hV := by
  letI := schemeModuleGroundLinear K f
  letI := schemeModuleGroundLinear K (p ≫ f)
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
  exact (affineCoverCotangentDerivedHOnePullback_refinement K f p U W Prod.fst (fun _ => inf_le_left)
    hAU hAW hU hW).trans
      (affineCoverCotangentDerivedHOnePullback_refinement K f p V W Prod.snd (fun _ => inf_le_right)
        hAV hAW hV hW).symm

end

end Uniruledness.AbelianCover
