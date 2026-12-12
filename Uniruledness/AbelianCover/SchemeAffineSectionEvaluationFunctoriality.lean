import Uniruledness.AbelianCover.SchemeAffineSectionEvaluation
import Uniruledness.AppendixA.AffineChartFunctionField

/-!
# Composition identities for affine section evaluations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K))
variable {A : Type u} [CommRing A] [Algebra K A]

private abbrev ground :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

set_option maxHeartbeats 2700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a section and then evaluating it agrees with
evaluation along the composite affine map. -/
theorem schemeAffineSectionEvaluation_app (j : Y ⟶ X) (q : Spec (CommRingCat.of A) ⟶ Y)
    (U : X.Opens) (h : ⊤ ≤ q ⁻¹ᵁ (j ⁻¹ᵁ U)) (h' : ⊤ ≤ (q ≫ j) ⁻¹ᵁ U)
    (hq : q ≫ (j ≫ f) = ground K (A := A)) (hq' : (q ≫ j) ≫ f = ground K (A := A))
    (x : Γ(X, U)) :
    schemeAffineSectionEvaluation K (j ≫ f) q (j ⁻¹ᵁ U) h hq (j.app U x) =
      schemeAffineSectionEvaluation K f (q ≫ j) U h' hq' x := by
  have he : j.app U ≫ q.appLE (j ⁻¹ᵁ U) ⊤ h = (q ≫ j).appLE U ⊤ h' := by
    rw [← Scheme.Hom.appLE_eq_app j]
    exact Scheme.Hom.appLE_comp_appLE q j U (j ⁻¹ᵁ U) ⊤ le_rfl h
  let E := Scheme.ΓSpecIso (CommRingCat.of A)
  change (q.appLE (j ⁻¹ᵁ U) ⊤ h ≫ E.hom) (j.app U x) =
    ((q ≫ j).appLE U ⊤ h' ≫ E.hom) x
  rw [← ConcreteCategory.comp_apply, ← Category.assoc, he]

set_option backward.isDefEq.respectTransparency false in
/-- A section restricted to an open contained in a preimage evaluates
along the same composite affine map. -/
theorem schemeAffineSectionEvaluation_appLE
    (j : Y ⟶ X) (q : Spec (CommRingCat.of A) ⟶ Y) (U : X.Opens) (V : Y.Opens)
    (h : V ≤ j ⁻¹ᵁ U) (hq : ⊤ ≤ q ⁻¹ᵁ V) (hComp : ⊤ ≤ (q ≫ j) ⁻¹ᵁ U)
    (hGround : q ≫ (j ≫ f) = ground K (A := A)) (x : Γ(X, U)) :
    schemeAffineSectionEvaluation K (j ≫ f) q V hq hGround (j.appLE U V h x) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((q ≫ j).appLE U ⊤ hComp x) := by
  let E := (Scheme.ΓSpecIso (CommRingCat.of A)).hom
  have he : j.appLE U V h ≫ q.appLE V ⊤ hq = (q ≫ j).appLE U ⊤ hComp :=
    Scheme.Hom.appLE_comp_appLE q j U V ⊤ h hq
  change E (q.appLE V ⊤ hq (j.appLE U V h x)) = _
  exact congrArg (fun a => E (a x)) he

theorem affineAppLE_congr {T : Scheme.{u}} {q q' : T ⟶ X} (h : q = q')
    (U : X.Opens) (hq : ⊤ ≤ q ⁻¹ᵁ U) (hq' : ⊤ ≤ q' ⁻¹ᵁ U) :
    q.appLE U ⊤ hq = q'.appLE U ⊤ hq' := by
  subst q'
  rfl

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a pulled-back section depends on the composite
affine map, also when the preimage open is presented by an equal open. -/
theorem schemeAffineSectionEvaluation_app_of_eq_open
    (j : Y ⟶ X) (q : Spec (CommRingCat.of A) ⟶ Y) {U : X.Opens} {V : Y.Opens}
    (hV : j ⁻¹ᵁ U = V) (hq : ⊤ ≤ q ⁻¹ᵁ V)
    (hComp : ⊤ ≤ (q ≫ j) ⁻¹ᵁ U)
    (hGround : q ≫ (j ≫ f) = ground K (A := A)) (x : Γ(X, U)) :
    schemeAffineSectionEvaluation K (j ≫ f) q V hq hGround
      (Y.presheaf.map (eqToHom (congrArg op hV)) (j.app U x)) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((q ≫ j).appLE U ⊤ hComp x) := by
  let h := hV.symm.le
  let r : op (j ⁻¹ᵁ U) ⟶ op V := (homOfLE h).op
  let E := (Scheme.ΓSpecIso (CommRingCat.of A)).hom
  have he : j.app U ≫ Y.presheaf.map r ≫ q.appLE V ⊤ hq = (q ≫ j).appLE U ⊤ hComp := by
    change j.app U ≫ Y.presheaf.map (homOfLE h).op ≫ q.appLE V ⊤ hq = _
    rw [Scheme.Hom.map_appLE, ← Scheme.Hom.appLE_eq_app j]
    exact Scheme.Hom.appLE_comp_appLE q j U (j ⁻¹ᵁ U) ⊤ le_rfl (hq.trans (q.preimage_mono h))
  change E (q.appLE V ⊤ hq (Y.presheaf.map r (j.app U x))) = _
  exact congrArg (fun a => E (a x)) he

set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
/-- An affine evaluation fixed by an endomorphism is unchanged when
the section is first pulled back by that endomorphism. -/
theorem schemeAffineSectionEvaluation_fixed (d : X ⟶ X) (q : Spec (CommRingCat.of A) ⟶ X)
    (hd : q ≫ d = q) (U : X.Opens) (hU : U ≤ d ⁻¹ᵁ U)
    (h : ⊤ ≤ q ⁻¹ᵁ U) (hq : q ≫ f = ground K (A := A)) (x : Γ(X, U)) :
    schemeAffineSectionEvaluation K f q U h hq (d.appLE U U hU x) =
      schemeAffineSectionEvaluation K f q U h hq x := by
  have he : d.appLE U U hU ≫ q.appLE U ⊤ h = q.appLE U ⊤ h :=
    (Scheme.Hom.appLE_comp_appLE q d U U ⊤ hU h).trans (affineAppLE_congr hd U _ h)
  let E := Scheme.ΓSpecIso (CommRingCat.of A)
  change (q.appLE U ⊤ h ≫ E.hom) (d.appLE U U hU x) = (q.appLE U ⊤ h ≫ E.hom) x
  rw [← ConcreteCategory.comp_apply, ← Category.assoc, he]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation along an affine chart recovers the actual chart
coordinates. -/
theorem schemeAffineSectionEvaluation_chart (q : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion q]
    (h : ⊤ ≤ q ⁻¹ᵁ (q ''ᵁ ⊤)) (hq : q ≫ f = ground K (A := A)) (x : A) :
    schemeAffineSectionEvaluation K f q (q ''ᵁ ⊤) h hq ((affineChartCoordinates q).hom x) = x := by
  let E := Scheme.ΓSpecIso (CommRingCat.of A)
  have he : q.appLE (q ''ᵁ ⊤) ⊤ h = (q.appIso ⊤).hom := (Scheme.Hom.appIso_hom' q ⊤).symm
  have hMap : (affineChartCoordinates q).hom ≫ q.appLE (q ''ᵁ ⊤) ⊤ h ≫ E.hom =
      𝟙 (CommRingCat.of A) := by
    rw [he]
    simp [affineChartCoordinates, E, Category.assoc]
  exact ConcreteCategory.congr_hom hMap x

end

end Uniruledness.AbelianCover
