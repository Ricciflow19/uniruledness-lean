import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Topology.Sheaves.Sheaf

/-!
# Injective sheaves of vector spaces are flasque
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

variable (K : Type u) [Ring K] (X : TopCat.{u})
variable [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} K)]

private abbrev siteTopology := Opens.grothendieckTopology X
private abbrev freePresheaf :=
  (Functor.whiskeringRight (Opens X)ᵒᵖ (Type u) (ModuleCat.{u} K)).obj (ModuleCat.free K)

private abbrev sheafify := presheafToSheaf (siteTopology X) (ModuleCat.{u} K)

private abbrev freeOpenSheaf (U : Opens X) : TopCat.Sheaf (ModuleCat.{u} K) X :=
  (freePresheaf K X ⋙ sheafify K X).obj (uliftYoneda.{u}.obj U)

private abbrev generatorAdjunction :=
  ((ModuleCat.adj K).whiskerRight (Opens X)ᵒᵖ).comp (sheafificationAdjunction (siteTopology X) (ModuleCat.{u} K))

private abbrev freeOpenSheafMap {U W : Opens X} (h : W ≤ U) :
    freeOpenSheaf K X W ⟶ freeOpenSheaf K X U :=
  (freePresheaf K X ⋙ sheafify K X).map (uliftYoneda.{u}.map (homOfLE h))

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem freeOpenSheafMap_mono {U W : Opens X} (h : W ≤ U) :
    Mono (freeOpenSheafMap K X h) := by
  let p := uliftYoneda.{u}.map (homOfLE h)
  letI : Mono ((freePresheaf K X).map p) := by
    constructor
    intro B a b hab
    apply NatTrans.ext
    funext S
    let D := ModuleCat.free.{u} K
    letI : Mono (D.map (p.app S)) := by
      apply (ModuleCat.mono_iff_injective _).mpr
      change Function.Injective (Finsupp.mapDomain (p.app S))
      apply Finsupp.mapDomain_injective
      intro x y _
      change ULift (S.unop ⟶ W) at x y
      rcases x with ⟨x⟩
      rcases y with ⟨y⟩
      exact congrArg ULift.up (Subsingleton.elim x y)
    apply (cancel_mono (D.map (p.app S))).mp
    exact congrArg (fun f => f.app S) hab
  exact inferInstanceAs (Mono ((sheafify K X).map ((freePresheaf K X).map p)))

private def freeOpenSheafHomEquiv (F : TopCat.Sheaf (ModuleCat.{u} K) X) (U : Opens X) :
    (freeOpenSheaf K X U ⟶ F) ≃ F.obj.obj (op U) :=
  ((generatorAdjunction K X).homEquiv (uliftYoneda.{u}.obj U) F).trans uliftYonedaEquiv

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem freeOpenSheafHomEquiv_restrict (F : TopCat.Sheaf (ModuleCat.{u} K) X)
    {U W : Opens X} (h : W ≤ U) (f : freeOpenSheaf K X U ⟶ F) :
    freeOpenSheafHomEquiv K X F W (freeOpenSheafMap K X h ≫ f) =
      F.obj.map (homOfLE h).op (freeOpenSheafHomEquiv K X F U f) := by
  let a := generatorAdjunction K X
  let j : W ⟶ U := homOfLE h
  let z := a.homEquiv (uliftYoneda.{u}.obj U) F f
  change uliftYonedaEquiv (a.homEquiv (uliftYoneda.{u}.obj W) F
    ((freePresheaf K X ⋙ sheafify K X).map (uliftYoneda.{u}.map j) ≫ f)) = _
  rw [a.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality z j.op).symm

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Injectivity in the sheaf category gives surjection on restriction
from every open set to a smaller open set. -/
theorem injectiveTopologicalModule_restrict_surjective
    (F : TopCat.Sheaf (ModuleCat.{u} K) X) [Injective F] {U W : Opens X} (h : W ≤ U) :
    Function.Surjective (F.obj.map (homOfLE h).op) := by
  intro s
  let f := (freeOpenSheafHomEquiv K X F W).symm s
  let j := freeOpenSheafMap K X h
  letI : Mono j := freeOpenSheafMap_mono K X h
  let q := Injective.factorThru f j
  refine ⟨freeOpenSheafHomEquiv K X F U q, ?_⟩
  rw [← freeOpenSheafHomEquiv_restrict K X F h q, Injective.comp_factorThru]
  exact (freeOpenSheafHomEquiv K X F W).apply_symm_apply s

end

end Uniruledness.AbelianCover
