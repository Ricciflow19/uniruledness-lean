import Uniruledness.AbelianCover.SchemeLineFramePullback

/-!
# A smaller open inherits the frame of an open immersion chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable {X Y : Scheme.{u}} (M : X.Modules) (q : Y ⟶ X) [IsOpenImmersion q]

private theorem smallerOpen_range {U : X.Opens} (h : U ≤ q.opensRange) :
    Set.range U.ι ⊆ Set.range q := by
  rw [← Scheme.Hom.coe_opensRange U.ι, ← Scheme.Hom.coe_opensRange q, U.opensRange_ι]
  exact h

private def smallerOpenLift {U : X.Opens} (h : U ≤ q.opensRange) : U.toScheme ⟶ Y :=
  IsOpenImmersion.lift q U.ι (smallerOpen_range q h)

private theorem smallerOpenLift_fac {U : X.Opens} (h : U ≤ q.opensRange) :
    smallerOpenLift q h ≫ q = U.ι := IsOpenImmersion.lift_fac _ _ _

private instance smallerOpenLift_isOpenImmersion {U : X.Opens} (h : U ≤ q.opensRange) :
    IsOpenImmersion (smallerOpenLift q h) := by
  letI : IsOpenImmersion (smallerOpenLift q h ≫ q) :=
    (smallerOpenLift_fac q h).symm ▸ inferInstanceAs (IsOpenImmersion U.ι)
  exact IsOpenImmersion.of_comp (smallerOpenLift q h) q

/-- Restrict an open immersion chart trivialization to a smaller open. -/
def schemeLineTrivializationOfSubopen (E : M.restrict q ≅ structureModule Y) (U : X.Opens)
    (h : U ≤ q.opensRange) : M.restrict U.ι ≅ structureModule U.toScheme :=
  restrictionFactorization (smallerOpenLift q h) q U.ι (smallerOpenLift_fac q h) M ≪≫
    restrictFrame (smallerOpenLift q h) E

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The smaller trivialization uses the restriction of the original
chart's section generator. -/
theorem schemeLineTrivializationOfSubopen_sectionValue (E : M.restrict q ≅ structureModule Y)
    (U : X.Opens) (h : U ≤ q.opensRange) :
    (schemeLineFrameOfTrivialization M U (schemeLineTrivializationOfSubopen M q E U h)).sectionValue =
      moduleSectionRestriction M h (schemeLineFrameOfOpenImmersionTrivialization M q E).sectionValue := by
  let r := U.opensRange_ι
  let D := schemeLineTrivializationOfSubopen M q E U h
  let s := (schemeLineFrameOfOpenImmersionTrivialization M q E).sectionValue
  let u := D.inv.app ⊤ (1 : Γ(U.toScheme, ⊤))
  have hs := schemeLineFrameOfOpenImmersionTrivialization_restrict_factorization M
    (smallerOpenLift q h) q U.ι (smallerOpenLift_fac q h) E ((le_of_eq r).trans h)
  let k : op U.ι.opensRange ⟶ op U := (eqToHom r.symm).op
  have hS := congrArg (fun a => M.presheaf.map k a) hs
  change M.presheaf.map k (M.presheaf.map (homOfLE ((le_of_eq r).trans h)).op s) =
    M.presheaf.map k (M.presheaf.map (eqToHom U.ι.image_top_eq_opensRange.symm).op u) at hS
  rw [schemeLineFrameOfTrivialization_sectionValue]
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op u = M.presheaf.map (homOfLE h).op s
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hS
  exact hS.symm

set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back frame on the preimage of the smaller open uses
the restriction of the pulled-back chart section. -/
theorem schemeLineTrivializationOfSubopen_pullback_sectionValue {Z : Scheme.{u}} (p : Z ⟶ X)
    (E : M.restrict q ≅ structureModule Y) (U : X.Opens) (h : U ≤ q.opensRange) :
    (schemeLineFramePullback p M U (schemeLineTrivializationOfSubopen M q E U h)).sectionValue =
      moduleSectionRestriction ((Scheme.Modules.pullback p).obj M) (p.preimage_mono h)
        (schemeModuleSectionPullback p M (schemeLineFrameOfOpenImmersionTrivialization M q E).sectionValue) := by
  rw [← schemeLineFramePullback_sectionValue, schemeLineTrivializationOfSubopen_sectionValue]
  exact schemeModuleSectionPullback_restrict p M h _

end

end Uniruledness.AbelianCover
