import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.RamificationInertia.Inertia

/-!
# The residue degree of an affine scheme map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem specResidueFieldMap_comm {A B : CommRingCat.{u}} (f : A ⟶ B) (q : Spec B) :
    let p := Spec.map f q
    (Scheme.Spec.residueFieldIso A p).hom ≫
      CommRingCat.ofHom (Ideal.ResidueField.map p.asIdeal q.asIdeal f.hom rfl) =
        (Spec.map f).residueFieldMap q ≫ (Scheme.Spec.residueFieldIso B q).hom := by
  let p := Spec.map f q
  let a := Localization.localRingHom p.asIdeal q.asIdeal f.hom rfl
  let e := AlgebraicGeometry.Spec.stalkIso A p
  let d := AlgebraicGeometry.Spec.stalkIso B q
  letI := Localization.isLocalHom_localRingHom p.asIdeal q.asIdeal f.hom rfl
  have h := Scheme.localRingHom_comp_stalkIso f q
  have hStalk : (Spec.map f).stalkMap q ≫ d.hom = e.hom ≫ CommRingCat.ofHom a := by
    change e.hom ≫ CommRingCat.ofHom a ≫ d.inv = (Spec.map f).stalkMap q at h
    rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (Scheme.Spec.residueFieldIso A p).hom ≫
      CommRingCat.ofHom (IsLocalRing.ResidueField.map a) = _
  rw [← cancel_epi ((Spec A).residue p)]
  simp only [Scheme.Spec.residue_residueFieldIso_hom_assoc,
    Scheme.Hom.residue_residueFieldMap_assoc, Scheme.Spec.residue_residueFieldIso_hom]
  change e.hom ≫ CommRingCat.ofHom (IsLocalRing.residue _) ≫
      CommRingCat.ofHom (IsLocalRing.ResidueField.map a) =
    (Spec.map f).stalkMap q ≫ d.hom ≫ CommRingCat.ofHom (IsLocalRing.residue _)
  rw [← Category.assoc ((Spec.map f).stalkMap q), hStalk, Category.assoc]
  rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The degree of a point's residue field extension under `Spec` is
the inertia degree of its prime ideal. -/
theorem affineScheme_residueDegree_eq_inertiaDeg (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (q : PrimeSpectrum B) :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))).residueDegree q = q.asIdeal.inertiaDeg A := by
  let f := CommRingCat.ofHom (algebraMap A B)
  let p := Spec.map f q
  letI : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  letI := ((Spec.map f).residueFieldMap q).hom.toAlgebra
  change Module.finrank ((Spec (CommRingCat.of A)).residueField p)
    ((Spec (CommRingCat.of B)).residueField q) = _
  rw [Ideal.inertiaDeg_eq p.asIdeal q.asIdeal]
  apply Algebra.finrank_eq_of_equiv_equiv
    (Scheme.Spec.residueFieldIso (CommRingCat.of A) p).commRingCatIsoToRingEquiv
    (Scheme.Spec.residueFieldIso (CommRingCat.of B) q).commRingCatIsoToRingEquiv
  exact congrArg CommRingCat.Hom.hom (specResidueFieldMap_comm f q)

end

end Uniruledness.AbelianCover
