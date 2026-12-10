import Uniruledness.AbelianCover.SchemeLineChernChangeGround
import Uniruledness.AbelianCover.SchemeLineChernIsomorphism
import Uniruledness.AbelianCover.SchemeLineChernPullback

/-!
# Comparing Chern classes of isomorphic geometric pullbacks
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

local instance chernPullbacksCompareHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

private theorem preimage_iSup_eq_top {X Y : Scheme.{u}} (r : Y ⟶ X) {I : Type}
    (U : I → X.Opens) (hU : iSup U = ⊤) :
    (⨆ i, r ⁻¹ᵁ U i) = ⊤ := by
  apply top_unique
  intro y _
  have hy : r y ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

private theorem preimage_finsetInf_isAffine {X Y : Scheme.{u}} (r : Y ⟶ X) [IsAffineHom r]
    {I : Type} [DecidableEq I] (U : I → X.Opens)
    (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (T : Finset I) (hT : T.Nonempty) :
    IsAffineOpen (T.inf (fun i => r ⁻¹ᵁ U i)) := by
  rw [← schemePreimage_cechInf r U T]
  exact (hA T hT).preimage r

variable (K : Type u) [Field K] {X Y T : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ Spec (CommRingCat.of K))
variable (p : T ⟶ X) (q : T ⟶ Y) [IsAffineHom p] [IsAffineHom q] [IsSeparated (q ≫ g)]
variable (h : p ≫ f = q ≫ g)
variable (M : X.Modules) (N : Y.Modules)
variable (e : (Scheme.Modules.pullback p).obj M ≅ (Scheme.Modules.pullback q).obj N)
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
variable (U : I → X.Opens) (V : J → Y.Opens)
variable (hA : ∀ R : Finset I, R.Nonempty → IsAffineOpen (R.inf U))
variable (hB : ∀ R : Finset J, R.Nonempty → IsAffineOpen (R.inf V))
variable (hU : iSup U = ⊤) (hV : iSup V = ⊤)
variable (E : ∀ i, M.restrict (U i).ι ≅ structureModule (U i).toScheme)
variable (F : ∀ i, N.restrict (V i).ι ≅ structureModule (V i).toScheme)

include e in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 9600000 in
set_option backward.isDefEq.respectTransparency false in
/-- If two pulled-back line modules are isomorphic on the same
ground scheme, their derived cotangent Chern classes agree. -/
theorem schemeLineDerivedChernClass_pullbacks_eq_of_iso :
    letI := schemeModuleGroundLinear K f
    letI := schemeModuleGroundLinear K g
    letI := schemeModuleGroundLinear K (p ≫ f)
    letI := schemeModuleGroundLinear K (q ≫ g)
    derivedCotangentGroundEquiv K h
      (affineCoverCotangentDerivedHOnePullback K f p U hA hU
        (schemeLineFrameDerivedChernClass K f M U hA hU
          (fun i => schemeLineFrameOfTrivialization M (U i) (E i)))) =
    affineCoverCotangentDerivedHOnePullback K g q V hB hV
      (schemeLineFrameDerivedChernClass K g N V hB hV
        (fun i => schemeLineFrameOfTrivialization N (V i) (F i))) := by
  letI := schemeModuleGroundLinear K f
  letI := schemeModuleGroundLinear K g
  letI := schemeModuleGroundLinear K (p ≫ f)
  letI := schemeModuleGroundLinear K (q ≫ g)
  let P := (Scheme.Modules.pullback p).obj M
  let Q := (Scheme.Modules.pullback q).obj N
  let U' := fun i => p ⁻¹ᵁ U i
  let V' := fun i => q ⁻¹ᵁ V i
  let hA' := preimage_finsetInf_isAffine p U hA
  let hB' := preimage_finsetInf_isAffine q V hB
  let hU' := preimage_iSup_eq_top p U hU
  let hV' := preimage_iSup_eq_top q V hV
  let E' := fun i => schemeLineFramePullback p M (U i) (E i)
  let F' := fun i => schemeLineFramePullback q N (V i) (F i)
  let C := derivedCotangentGroundEquiv K h
  calc
    _ = C (schemeLineFrameDerivedChernClass K (p ≫ f) P U' hA' hU' E') :=
      congrArg C (schemeLineFrameDerivedChernClass_pullback K f p U M E hA hA' hU hU')
    _ = schemeLineFrameDerivedChernClass K (q ≫ g) P U' hA' hU' E' :=
      derivedCotangentGroundEquiv_chernClass K h P U' hA' hU' E'
    _ = schemeLineFrameDerivedChernClass K (q ≫ g) Q V' hB' hV' F' :=
      schemeLineDerivedChernClass_eq_of_iso K (q ≫ g) U' e E' V' hA' hB' hU' hV' F'
    _ = _ := (schemeLineFrameDerivedChernClass_pullback K g q V N F hB hB' hV hV').symm

end

end Uniruledness.AbelianCover
