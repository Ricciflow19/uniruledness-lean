import Uniruledness.AbelianCover.AffineOpenModuleSectionEquiv
import Uniruledness.AbelianCover.SchemeCotangentAffineRestrictionFrame

/-!
# The affine relative cotangent frame and its universal derivative
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 650000 in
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
  let R : T ≅ M.restrict j := schemeAffineOpenCotangentRestrictionIso K f hU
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
    let z₀ := affineCotangentSheafSectionsEquiv K A z
    have h := moduleSpecΓFunctor_mapIso_apply R z₀
    exact (congrArg (affineOpenModuleSectionEquiv hU M) h).trans
      (affineOpenModuleSectionEquiv_apply hU M (R.hom.app ⊤ z₀))
  have hD (a : A) : E (D K A a) = d.d a := by
    let b : Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv a
    let z : Γ(T, ⊤) := affineCotangentSheafSectionsEquiv K A (D K A a)
    have hEq : X.presheaf.map q ≫ (j.appIso ⊤).hom = (Scheme.ΓSpecIso A).inv :=
      schemeCotangentAffineOpen_appIso_top hU
    have hb := ConcreteCategory.congr_hom hEq a
    change (j.appIso ⊤).hom (X.presheaf.map q a) = b at hb
    have hb' : (j.appIso ⊤).inv b = X.presheaf.map q a := by
      rw [← hb, (j.appIso ⊤).hom_inv_id_apply]
    let y : Γ(M, W) := d.d ((j.appIso ⊤).inv b)
    have hValue : R.hom.app ⊤ z = y :=
      schemeAffineOpenCotangentRestrictionIso_derivative K f hU a
    have hRestrict : M.presheaf.map p y = d.d a := by
      have h := (congrArg (fun x : Γ(X, W) => d.d x) hb').trans (d.d_map q a)
      change y = M.presheaf.map q (d.d a) at h
      rw [h, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
        show q ≫ p = 𝟙 (op U) from Subsingleton.elim _ _, M.presheaf.map_id, ConcreteCategory.id_apply]
    have heval : E (D K A a) = M.presheaf.map p (R.hom.app ⊤ z) := by
      have hId (w : Γ(M.restrict j, ⊤)) : (M.restrictAppIso j ⊤).hom w = w := rfl
      simpa only [hId] using hE (D K A a)
    exact heval.trans ((congrArg (M.presheaf.map p) hValue).trans hRestrict)
  exact ⟨E, hD⟩

end

end Uniruledness.AbelianCover
