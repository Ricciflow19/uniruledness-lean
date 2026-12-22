import Uniruledness.AbelianCover.SchemeCotangentAffineGround

/-!
# Evaluating scheme sections along maps from affine schemes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

private abbrev specGround (A : Type u) [CommRing A] [Algebra K A] :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

theorem specMap_comp_affineGround (a : A →ₐ[K] B) :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) =
      Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun r : K →+* B => Spec.map (CommRingCat.ofHom r)) (RingHom.ext a.commutes)

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate functions on an open along a map from an affine scheme
over the same ground ring. -/
def schemeAffineSectionEvaluation (g : Spec (CommRingCat.of A) ⟶ X) (U : X.Opens)
    (hg : ⊤ ≤ g ⁻¹ᵁ U) (hGround : g ≫ f = specGround K A) :
    (schemeSectionsOver K f).obj (op U) →ₐ[K] A := by
  let e := Scheme.ΓSpecIso (CommRingCat.of A)
  refine
    { toRingHom := (g.appLE U ⊤ hg ≫ e.hom).hom
      commutes' k := ?_ }
  have h : schemeSectionsGroundHom K f U ≫ g.appLE U ⊤ hg ≫ e.hom =
      CommRingCat.ofHom (algebraMap K A) := by
    rw [← Category.assoc]
    have hComp : schemeSectionsGroundHom K f U ≫ g.appLE U ⊤ hg =
        schemeSectionsGroundHom K (g ≫ f) ⊤ := by
      simp only [schemeSectionsGroundHom, Category.assoc, Scheme.Hom.appLE_comp_appLE]
    rw [hComp, hGround]
    change schemeSectionsGroundHom K (Spec.map (CommRingCat.ofHom (algebraMap K A))) ⊤ ≫ e.hom = _
    rw [schemeSectionsGroundHom_affine K (CommRingCat.of A)]
    have hId : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)).op =
        𝟙 (op (⊤ : (Spec (CommRingCat.of A)).Opens)) := Subsingleton.elim _ _
    rw [hId, (Spec (CommRingCat.of A)).presheaf.map_id]
    simp only [Category.comp_id, Category.assoc, e, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom h k

private theorem sectionAppLE_congr {Y Z : Scheme.{u}} {a b : Y ⟶ Z} (h : a = b)
    (U : Z.Opens) (ha : ⊤ ≤ a ⁻¹ᵁ U) (hb : ⊤ ≤ b ⁻¹ᵁ U) :
    a.appLE U ⊤ ha = b.appLE U ⊤ hb := by
  subst b
  rfl

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating restricted functions after a map of affine coordinate
rings agrees with evaluating first and applying that ring map. -/
theorem schemeAffineSectionEvaluation_comp_restrict
    (g : Spec (CommRingCat.of A) ⟶ X) (g' : Spec (CommRingCat.of B) ⟶ X)
    (a : A →ₐ[K] B) (he : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ g = g')
    {U V : X.Opens} (h : V ≤ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) (hg' : ⊤ ≤ g' ⁻¹ᵁ V)
    (hGround : g ≫ f = specGround K A) (hGround' : g' ≫ f = specGround K B) :
    (schemeAffineSectionEvaluation K f g' V hg' hGround').comp
        ((schemeSectionsOver K f).map (homOfLE h).op).hom =
      a.comp (schemeAffineSectionEvaluation K f g U hg hGround) := by
  let b : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom a.toRingHom
  let q := Spec.map b
  let eA := Scheme.ΓSpecIso (CommRingCat.of A)
  let eB := Scheme.ΓSpecIso (CommRingCat.of B)
  let i : op U ⟶ op V := (homOfLE h).op
  have hq : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ q ⁻¹ᵁ ⊤ := by simp
  have hTop : q.appLE ⊤ ⊤ hq = q.appTop := q.appLE_eq_app (U := ⊤)
  have hNaturality : q.appTop ≫ eB.hom = eA.hom ≫ b := Scheme.ΓSpecIso_naturality b
  have hEq : X.presheaf.map i ≫ g'.appLE V ⊤ hg' ≫ eB.hom = g.appLE U ⊤ hg ≫ eA.hom ≫ b := by
    rw [← Category.assoc, Scheme.Hom.map_appLE]
    have hApp : g'.appLE U ⊤ (hg'.trans (g'.preimage_mono h)) =
        g.appLE U ⊤ hg ≫ q.appLE ⊤ ⊤ hq :=
      (sectionAppLE_congr he U _ _).symm.trans (Scheme.Hom.appLE_comp_appLE q g U ⊤ ⊤ hg hq).symm
    rw [hApp, Category.assoc, hTop, hNaturality]
  apply AlgHom.ext
  intro x
  exact ConcreteCategory.congr_hom hEq x

end

end Uniruledness.AbelianCover
