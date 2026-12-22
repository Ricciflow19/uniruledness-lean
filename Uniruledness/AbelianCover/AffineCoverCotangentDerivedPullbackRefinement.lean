import Uniruledness.AbelianCover.AffineCoverCotangentDerivedPullback
import Uniruledness.AbelianCover.AffineCoverCotangentDerivedRefinement
import Uniruledness.AbelianCover.CotangentCechPullbackRefinement

/-!
# Affine refinement and pullback on derived cotangent cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

universe u

noncomputable section

local instance cotangentDerivedPullbackRefinementHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable (p : Y ⟶ X) [IsAffineHom p]
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

private theorem pullbackCover_iSup {L : Type} (W : L → X.Opens) (hW : iSup W = ⊤) :
    (⨆ j, p ⁻¹ᵁ W j) = ⊤ := by
  apply top_unique
  intro y _
  have hy : p y ∈ iSup W := by rw [hW]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

private theorem pullbackCover_intersection_affine {L : Type} [DecidableEq L] (W : L → X.Opens)
    (hW : ∀ T : Finset L, T.Nonempty → IsAffineOpen (T.inf W)) (T : Finset L) (hT : T.Nonempty) :
    IsAffineOpen (T.inf (fun i => p ⁻¹ᵁ W i)) := by
  rw [← schemePreimage_cechInf p W T]
  exact (hW T hT).preimage p

set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Refining the finite affine cover gives the same pullback map
between the first algebraic cotangent sheaf cohomology groups. -/
theorem affineCoverCotangentDerivedHOnePullback_refinement
    (U : I → X.Opens) (V : J → X.Opens) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))
    (hAU : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (hAV : ∀ T : Finset J, T.Nonempty → IsAffineOpen (T.inf V))
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) :
    letI := schemeModuleGroundLinear K f
    letI := schemeModuleGroundLinear K (p ≫ f)
    affineCoverCotangentDerivedHOnePullback K f p U hAU hU =
      affineCoverCotangentDerivedHOnePullback K f p V hAV hV := by
  letI := schemeModuleGroundLinear K f
  letI := schemeModuleGroundLinear K (p ≫ f)
  let U' (i : I) := p ⁻¹ᵁ U i
  let V' (j : J) := p ⁻¹ᵁ V j
  let hU' := pullbackCover_iSup p U hU
  let hV' := pullbackCover_iSup p V hV
  let hAU' := pullbackCover_intersection_affine p U hAU
  let hAV' := pullbackCover_intersection_affine p V hAV
  let h' (j : J) : V' j ≤ U' (ρ j) := p.preimage_mono (hρ j)
  let E := affineCoverCotangentCechDerivedHOneEquiv K f U hAU hU
  let F := affineCoverCotangentCechDerivedHOneEquiv K f V hAV hV
  let E' := affineCoverCotangentCechDerivedHOneEquiv K (p ≫ f) U' hAU' hU'
  let F' := affineCoverCotangentCechDerivedHOneEquiv K (p ≫ f) V' hAV' hV'
  let P := schemeCotangentPresheaf K f
  let Q := schemeCotangentPresheaf K (p ≫ f)
  let R := modulePresheafCechRefinementHOne P U V ρ hρ
  let R' := modulePresheafCechRefinementHOne Q U' V' ρ h'
  let L := schemeCotangentCechHOnePullback (K := K) (p := p) (U := U) (f := f)
  let L' := schemeCotangentCechHOnePullback (K := K) (p := p) (U := V) (f := f)
  apply LinearMap.ext
  intro x
  let c := E.symm x
  have hc : F.symm x = R c := by
    apply F.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (E.apply_symm_apply x).symm.trans
      (affineCoverCotangentCechDerivedHOneEquiv_refinement K f U V ρ hρ hAU hAV hU hV c).symm
  change E' (L c) = F' (L' (F.symm x))
  rw [hc]
  have hp : L' (R c) = R' (L c) := schemeCotangentCechHOnePullback_refinement p U V ρ hρ f c
  rw [hp]
  exact (affineCoverCotangentCechDerivedHOneEquiv_refinement K (p ≫ f) U' V' ρ h'
    hAU' hAV' hU' hV' (L c)).symm

end

end Uniruledness.AbelianCover
