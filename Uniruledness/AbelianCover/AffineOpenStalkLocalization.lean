import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Stalk localizations on an actual affine open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (p : Spec Γ(X, U))

/-- The point corresponding to a prime of an affine open belongs to that open. -/
theorem affineOpen_fromSpec_mem : hU.fromSpec p ∈ U := by
  change hU.fromSpec p ∈ (U : Set X)
  rw [← hU.range_fromSpec]
  exact ⟨p, rfl⟩

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking the germ of an affine section is localization at the
corresponding prime, including the specified map from the section ring. -/
def affineOpenStalkAlgEquivLocalization :
    letI := (X.presheaf.germ U (hU.fromSpec p) (affineOpen_fromSpec_mem hU p)).hom.toAlgebra
    X.presheaf.stalk (hU.fromSpec p) ≃ₐ[Γ(X, U)] Localization.AtPrime p.asIdeal := by
  let A := Γ(X, U)
  let j := hU.fromSpec
  let x := j p
  let hx := affineOpen_fromSpec_mem hU p
  letI : Algebra A (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let e := asIso (j.stalkMap p) ≪≫ AlgebraicGeometry.Spec.stalkIso A p
  have hG : X.presheaf.germ U x hx ≫ j.stalkMap p =
      (Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.germ ⊤ p trivial := by
    rw [j.germ_stalkMap U p hx, hU.fromSpec_app_self, Category.assoc, (Spec A).presheaf.germ_res]
  have h : X.presheaf.germ U x hx ≫ e.hom =
      CommRingCat.ofHom (algebraMap A (Localization.AtPrime p.asIdeal)) := by
    change X.presheaf.germ U x hx ≫ j.stalkMap p ≫ (AlgebraicGeometry.Spec.stalkIso A p).hom = _
    rw [← Category.assoc, hG, Category.assoc, AlgebraicGeometry.Spec.germ_stalkMapIso_hom,
      Iso.inv_hom_id_assoc]
  exact { e.commRingCatIsoToRingEquiv with
    commutes' := fun a => congrArg (fun k : A ⟶ CommRingCat.of (Localization.AtPrime p.asIdeal) => k a) h }

set_option backward.isDefEq.respectTransparency false in
theorem affineOpenStalk_isLocalization :
    letI := (X.presheaf.germ U (hU.fromSpec p) (affineOpen_fromSpec_mem hU p)).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec p)) p.asIdeal := by
  letI := (X.presheaf.germ U (hU.fromSpec p) (affineOpen_fromSpec_mem hU p)).hom.toAlgebra
  exact IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl
    (affineOpenStalkAlgEquivLocalization hU p).symm

set_option backward.isDefEq.respectTransparency false in
theorem affineOpenStalk_isLocalization_of_point_eq {x : X} (hx : x ∈ U) (h : hU.fromSpec p = x) :
    letI := p.isPrime
    letI := (X.presheaf.germ U x hx).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal := by
  subst x
  exact affineOpenStalk_isLocalization hU p

end

end Uniruledness.AbelianCover
