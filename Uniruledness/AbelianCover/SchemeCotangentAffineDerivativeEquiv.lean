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

set_option maxHeartbeats 160000 in
private theorem universalCotangentDerivation_transport {Y : Scheme.{u}} {g g' : Y ⟶ Spec ↧K}
    (h : g = g') (U : Y.Opens) (x : Γ(Y, U)) :
    (eqToHom (congrArg (schemeRelativeCotangentSheaf K) h)).app U
        ((schemeCotangentSheafUniversalDerivation K g).d x) =
      (schemeCotangentSheafUniversalDerivation K g').d x := by
  cases h
  simp only [eqToHom_refl, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] <;> rfl

set_option maxHeartbeats 1100000 in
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
    let z₀ := affineCotangentSheafSectionsEquiv K A z
    have h := moduleSpecΓFunctor_mapIso_apply R z₀
    exact (congrArg (affineOpenModuleSectionEquiv hU M) h).trans
      (affineOpenModuleSectionEquiv_apply hU M (R.hom.app ⊤ z₀))
  have hR (z : Γ(T, ⊤)) :
      R.hom.app ⊤ z = i.inv.app ⊤
        ((eqToHom (congrArg (schemeRelativeCotangentSheaf K) hg.symm)).app ⊤ (e.inv.app ⊤ z)) := by
    rfl
  have hD (a : A) : E (D K A a) = d.d a := by
    let b : Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv a
    let z : Γ(T, ⊤) := affineCotangentSheafSectionsEquiv K A (D K A a)
    let Φ := (eqToHom (congrArg (schemeRelativeCotangentSheaf K) hg.symm)).app
      (⊤ : (Spec A).Opens)
    let d₀ := schemeCotangentSheafUniversalDerivation K g
    let d₁ := schemeCotangentSheafUniversalDerivation K (j ≫ f)
    have he : e.inv.app ⊤ z = d₀.d b := schemeAffineCotangentSheafIso_inv_derivative K A a
    have hEq : X.presheaf.map q ≫ (j.appIso ⊤).hom = (Scheme.ΓSpecIso A).inv :=
      schemeCotangentAffineOpen_appIso_top hU
    have hb := ConcreteCategory.congr_hom hEq a
    change (j.appIso ⊤).hom (X.presheaf.map q a) = b at hb
    have hb' : (j.appIso ⊤).inv b = X.presheaf.map q a := by
      rw [← hb, (j.appIso ⊤).hom_inv_id_apply]
    let y : Γ(M, W) := d.d ((j.appIso ⊤).inv b)
    have hi : i.hom.app ⊤ y = d₁.d b :=
      schemeRelativeCotangentSheafRestrictIso_derivative K f j ⊤ b
    have hΦ : Φ (d₀.d b) = d₁.d b :=
      universalCotangentDerivation_transport K (Y := Spec A) (g := g) (g' := j ≫ f) hg.symm ⊤ b
    have hValue : R.hom.app ⊤ z = y := by
      calc
        _ = i.inv.app ⊤ (Φ (e.inv.app ⊤ z)) := hR z
        _ = i.inv.app ⊤ (d₁.d b) := congrArg (i.inv.app ⊤) ((congrArg Φ he).trans hΦ)
        _ = i.inv.app ⊤ (i.hom.app ⊤ y) := congrArg (i.inv.app ⊤) hi.symm
        _ = y := congrArg (fun H : M.restrict j ⟶ M.restrict j => H.app ⊤ y) i.hom_inv_id
    have hRestrict : M.presheaf.map p y = d.d a := by
      have h := (congrArg (fun x : Γ(X, W) => d.d x) hb').trans (d.d_map q a)
      change y = M.presheaf.map q (d.d a) at h
      rw [h, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
        show q ≫ p = 𝟙 (op U) from Subsingleton.elim _ _, M.presheaf.map_id, ConcreteCategory.id_apply]
    have heval : E (D K A a) = M.presheaf.map p (R.hom.app ⊤ z) := by
      simpa only [Scheme.Modules.restrictAppIso, Iso.refl_hom, ConcreteCategory.id_apply] using
        hE (D K A a)
    exact heval.trans ((congrArg (M.presheaf.map p) hValue).trans hRestrict)
  exact ⟨E, hD⟩

end

end Uniruledness.AbelianCover
