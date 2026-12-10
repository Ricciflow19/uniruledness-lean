import Uniruledness.AbelianCover.AffineCotangentSheafComparison
import Uniruledness.AbelianCover.AffineOpenModuleSectionEquiv
import Uniruledness.AbelianCover.SchemeCotangentSheafOpenImmersion
import Uniruledness.AbelianCover.SchemeCotangentSheafSectionMap

/-!
# The canonical cotangent presheaf map is an isomorphism on affine opens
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

set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, the canonical map from the differentials of
its section ring to its relative cotangent sheaf sections is bijective. -/
theorem schemeRelativeCotangentToSheafSections_affine_bijective
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective ((schemeRelativeCotangentToSheafSections K f).app (op U)) := by
  let A := Γ(X, U)
  letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
  let j := hU.fromSpec
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  let M := schemeRelativeCotangentSheaf K f
  letI : Module A Γ(M, U) := (M.val.obj (op U)).isModule
  letI : Module K Γ(M, U) := schemeModuleGroundAction K f M U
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
  let m : Ω[A⁄K] →ₗ[K] Γ(M, U) := schemeCotangentDerivationSectionMap K f M d (op U)
  have heq (x : Ω[A⁄K]) : m x = E x := by
    have hx : x ∈ Submodule.span A (Set.range (D K A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction (p := fun x _ => m x = E x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      exact (schemeCotangentDerivationSectionMap_D K f M d (op U) a).trans (hD a).symm
    · simp only [map_zero]
    · intro x y _ _ hx hy
      simp only [map_add, hx, hy]
    · intro a x _ hx
      have hm : m (a • x) = a • m x :=
        schemeCotangentDerivationSectionMap_smul K f M d (op U) a x
      rw [hm, E.map_smul]
      exact congrArg (fun z : Γ(M, U) => a • z) hx
  change Function.Bijective (fun x : Ω[A⁄K] => (m x : Γ(M, U)))
  rw [show (fun x : Ω[A⁄K] => (m x : Γ(M, U))) = E from funext heq]
  exact E.bijective

end

end Uniruledness.AbelianCover
