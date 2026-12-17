import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Uniruledness.AbelianCover.ModuleCechLifting

/-!
# Injective scheme modules have surjective section restrictions
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (X : Scheme.{u})

private abbrev openSectionFree (X : Scheme.{u}) :=
  PresheafOfModules.free.{u} X.ringCatSheaf.obj

private abbrev openSectionSheafification (X : Scheme.{u}) :=
  PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)

private abbrev openSectionGenerator (X : Scheme.{u}) (U : X.Opens) : X.Modules :=
  (openSectionSheafification X).obj ((openSectionFree X).obj (uliftYoneda.{u}.obj U))

private abbrev openSectionAdjunction (X : Scheme.{u}) :=
  (PresheafOfModules.freeAdjunction X.ringCatSheaf.obj).comp
    (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj))

private def openSectionGeneratorMap {U V : X.Opens} (h : V ≤ U) :
    openSectionGenerator X V ⟶ openSectionGenerator X U :=
  (openSectionSheafification X).map ((openSectionFree X).map (uliftYoneda.{u}.map (homOfLE h)))

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem openSectionGeneratorMap_mono {U V : X.Opens} (h : V ≤ U) :
    Mono (openSectionGeneratorMap X h) := by
  let p := uliftYoneda.{u}.map (homOfLE h)
  let F := openSectionFree X
  letI : Mono (F.map p) := by
    constructor
    intro A f g hfg
    ext1 W
    let D := ModuleCat.free (X.ringCatSheaf.obj.obj W)
    letI : Mono (D.map (p.app W)) := by
      apply (ModuleCat.mono_iff_injective _).mpr
      change Function.Injective (Finsupp.mapDomain (p.app W))
      apply Finsupp.mapDomain_injective
      intro x y _
      change ULift (W.unop ⟶ V) at x y
      rcases x with ⟨x⟩
      rcases y with ⟨y⟩
      exact congrArg ULift.up (Subsingleton.elim x y)
    apply (cancel_mono (D.map (p.app W))).mp
    exact congrArg (fun a => a.app W) hfg
  exact inferInstanceAs (Mono ((openSectionSheafification X).map (F.map p)))

/-- The sheafification of the free module on an open's representable
presheaf represents evaluation of scheme modules on that open. -/
private def openSectionHomEquiv (M : X.Modules) (U : X.Opens) :
    (openSectionGenerator X U ⟶ M) ≃ Γ(M, U) :=
  ((openSectionAdjunction X).homEquiv (uliftYoneda.{u}.obj U) M).trans uliftYonedaEquiv

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem openSectionHomEquiv_natural (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (p : openSectionGenerator X U ⟶ M) :
    openSectionHomEquiv X M V (openSectionGeneratorMap X h ≫ p) =
      moduleRes M h (openSectionHomEquiv X M U p) := by
  let a := openSectionAdjunction X
  let j : V ⟶ U := homOfLE h
  let z := a.homEquiv (uliftYoneda.{u}.obj U) M p
  change uliftYonedaEquiv (a.homEquiv (uliftYoneda.{u}.obj V) M
    ((openSectionFree X ⋙ openSectionSheafification X).map (uliftYoneda.{u}.map j) ≫ p)) = _
  rw [a.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality z j.op).symm

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
/-- An injective scheme module is flasque: any section on a smaller
open extends to the larger open. -/
theorem injectiveSchemeModule_restrict_surjective (M : X.Modules) [Injective M]
    {U V : X.Opens} (h : V ≤ U) : Function.Surjective (moduleRes M h) := by
  intro x
  let p := (openSectionHomEquiv X M V).symm x
  let j := openSectionGeneratorMap X h
  letI : Mono j := openSectionGeneratorMap_mono X h
  let q := Injective.factorThru p j
  refine ⟨openSectionHomEquiv X M U q, ?_⟩
  rw [← openSectionHomEquiv_natural X M h q, Injective.comp_factorThru]
  exact (openSectionHomEquiv X M V).apply_symm_apply x

end

end Uniruledness.AbelianCover
