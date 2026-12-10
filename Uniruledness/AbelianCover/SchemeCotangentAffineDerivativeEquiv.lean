import Uniruledness.AbelianCover.AffineCotangentSheafComparison
import Uniruledness.AbelianCover.AffineOpenModuleSectionEquiv
import Uniruledness.AbelianCover.SchemeCotangentSheafOpenImmersion

/-!
# The affine relative cotangent frame and its universal derivative
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency false in
private theorem universalCotangentDerivation_transport {Y : Scheme.{u}} {g g' : Y ⟶ Spec ↧K}
    (h : g = g') (U : Y.Opens) (x : Γ(Y, U)) :
    (eqToHom (congrArg (schemeRelativeCotangentSheaf K) h)).app U
        ((schemeCotangentSheafUniversalDerivation K g).d x) =
      (schemeCotangentSheafUniversalDerivation K g').d x := by
  subst g'
  rfl

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine section equivalence sends the differential of each
coordinate-ring section to its universal sheaf derivative. -/
theorem schemeRelativeCotangentAffineDerivativeEquiv {U : X.Opens} (hU : IsAffineOpen U) :
    let A := Γ(X, U)
    letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
    let M := schemeRelativeCotangentSheaf K f
    ∃ E : Ω[A⁄K] ≃ₗ[A] Γ(M, U), ∀ a : A,
      E (D K A a) = (schemeCotangentSheafUniversalDerivation K f).d a := by
  let A := Γ(X, U)
  letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
  let j := hU.fromSpec
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  let M := schemeRelativeCotangentSheaf K f
  letI : Module A Γ(M, U) := (M.val.obj (op U)).isModule
  let T := affineCotangentSheaf K A
  let g := affineStructureMorph K A
  have hg : j ≫ f = g := schemeCotangentAffineOpen_fromSpec_comp K f hU
  let e := schemeAffineCotangentSheafIso K A
  let i := schemeRelativeCotangentSheafRestrictIso K f j
  let R : T ≅ M.restrict j := e.symm ≪≫ eqToIso (congrArg (schemeRelativeCotangentSheaf K) hg.symm) ≪≫ i.symm
  let G := moduleSpecΓFunctor (R := A)
  let E : Ω[A⁄K] ≃ₗ[A] Γ(M, U) :=
    (affineCotangentSheafSectionsEquiv K A).trans
      (((G.mapIso R).toLinearEquiv).trans (affineOpenModuleSectionEquiv hU M))
  let W := j ''ᵁ (⊤ : (Spec A).Opens)
  let hW : W = U := j.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  let p : op W ⟶ op U := (eqToHom hW.symm).op
  let q : op U ⟶ op W := (eqToHom hW).op
  let d := schemeCotangentSheafUniversalDerivation K f
  have hE (z : Ω[A⁄K]) :
      E z = M.presheaf.map p ((M.restrictAppIso j ⊤).hom
        (R.hom.app ⊤ (affineCotangentSheafSectionsEquiv K A z))) := by
    change affineOpenModuleSectionEquiv hU M
        ((G.mapIso R).toLinearEquiv (affineCotangentSheafSectionsEquiv K A z)) = _
    rw [affineOpenModuleSectionEquiv_apply, moduleSpecΓFunctor_mapIso_apply]
  have hR (z : Γ(T, ⊤)) :
      R.hom.app ⊤ z = i.inv.app ⊤
        ((eqToHom (congrArg (schemeRelativeCotangentSheaf K) hg.symm)).app ⊤ (e.inv.app ⊤ z)) := by
    simp only [R, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hD (a : A) : E (D K A a) = d.d a := by
    let b := (Scheme.ΓSpecIso A).inv a
    have he := schemeAffineCotangentSheafIso_inv_derivative K A a
    have hEq : X.presheaf.map q ≫ (j.appIso ⊤).hom = (Scheme.ΓSpecIso A).inv :=
      schemeCotangentAffineOpen_appIso_top hU
    have hb := ConcreteCategory.congr_hom hEq a
    change (j.appIso ⊤).hom (X.presheaf.map q a) = b at hb
    have hb' : (j.appIso ⊤).inv b = X.presheaf.map q a := by
      rw [← hb, (j.appIso ⊤).hom_inv_id_apply]
    have hi := schemeRelativeCotangentSheafRestrictIso_derivative K f j ⊤ b
    rw [hE, hR]
    change M.presheaf.map p (i.inv.app ⊤
      ((eqToHom (congrArg (schemeRelativeCotangentSheaf K) hg.symm)).app ⊤
        (e.inv.app ⊤ (affineCotangentSheafSectionsEquiv K A (D K A a))))) = d.d a
    rw [show e.inv.app ⊤ (affineCotangentSheafSectionsEquiv K A (D K A a)) =
      (schemeCotangentSheafUniversalDerivation K g).d b from he,
      universalCotangentDerivation_transport K hg.symm ⊤ b, ← hi]
    change M.presheaf.map p (i.inv.app ⊤ (i.hom.app ⊤ (d.d ((j.appIso ⊤).inv b)))) = d.d a
    have hInv : i.inv.app ⊤ (i.hom.app ⊤ (d.d ((j.appIso ⊤).inv b))) =
        (d.d ((j.appIso ⊤).inv b) : Γ(M, W)) :=
      congrArg (fun u => u.app ⊤ (d.d ((j.appIso ⊤).inv b))) i.hom_inv_id
    rw [hInv, hb']
    have h := d.d_map q a
    change d.d (X.presheaf.map q a) = M.presheaf.map q (d.d a) at h
    rw [h, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
      show q ≫ p = 𝟙 (op U) from Subsingleton.elim _ _, M.presheaf.map_id, ConcreteCategory.id_apply]
  exact ⟨E, hD⟩

end

end Uniruledness.AbelianCover
