import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Residue degree over a field, computed in an affine chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable (K S : Type u) [Field K] [CommRing S] [Algebra K S]
  {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K))
  (f : Spec (CommRingCat.of S) ⟶ X) [IsOpenImmersion f]

set_option backward.isDefEq.respectTransparency false in
/-- The geometric residue degree over a field is the dimension of the
usual residue field of the prime in any compatible affine chart. -/
theorem affineChart_residueDegree_eq_finrank
    (h : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K S)))
    (p : PrimeSpectrum S) :
    g.residueDegree (f p) =
      Module.finrank K (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) := by
  let A := CommRingCat.of K
  let B := CommRingCat.of S
  let E := Scheme.Spec.residueFieldIsoOfField (g (f p))
  let D := asIso (f.residueFieldMap p) ≪≫ Scheme.Spec.residueFieldIso B p
  letI := (g.residueFieldMap (f p)).hom.toAlgebra
  change Module.finrank ((Spec A).residueField (g (f p))) (X.residueField (f p)) =
    Module.finrank K p.asIdeal.ResidueField
  apply Algebra.finrank_eq_of_equiv_equiv E.commRingCatIsoToRingEquiv D.commRingCatIsoToRingEquiv
  have he : E.inv ≫ g.residueFieldMap (f p) ≫ D.hom =
      CommRingCat.ofHom (algebraMap K p.asIdeal.ResidueField) := by
    change E.inv ≫ g.residueFieldMap (f p) ≫
      (f.residueFieldMap p ≫ (Scheme.Spec.residueFieldIso B p).hom) = _
    rw [Scheme.Spec.residueFieldIsoOfField_inv_assoc, Scheme.Γevaluation_naturality_assoc,
      Scheme.Γevaluation_naturality_assoc]
    nth_rw 1 [← Category.assoc (g.appTop) (f.appTop)]
    rw [← Scheme.Hom.comp_appTop, h, ← Scheme.ΓSpecIso_inv_naturality_assoc]
    change CommRingCat.ofHom (algebraMap K S) ≫
        (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.germ ⊤ p trivial ≫
          (Spec B).residue p ≫ (Scheme.Spec.residueFieldIso B p).hom = _
    rw [← Scheme.Spec.algebraMap_residueFieldIso_inv_assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl
  have hc : E.hom ≫ CommRingCat.ofHom (algebraMap K p.asIdeal.ResidueField) =
      g.residueFieldMap (f p) ≫ D.hom := by
    rw [← he, Iso.hom_inv_id_assoc]
  exact congrArg CommRingCat.Hom.hom hc

end

end Uniruledness.AbelianCover
